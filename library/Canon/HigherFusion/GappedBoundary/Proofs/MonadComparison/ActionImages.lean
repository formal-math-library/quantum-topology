/-
Whiskering by the left adjoint, then acting, at images of a strict adjunction.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionCorner
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleMonads
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerAction

/-!
# The action of an image of the walking adjunction

At named images of the witness of the letter followed by the left adjoint, whiskering by the left
adjoint and then acting is an equivalence, and at the image of an arrow between arrows its class is
that of the whiskered arrow followed by the action.

## Main results

* `HigherFusion.isEquivalence_moduleAction_read`
* `HigherFusion.homMk_moduleAction_image`
* `HigherFusion.isRow_moduleWitness`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open HigherFusion.SplitColimits (imageCell)
open HigherFusion.AdjunctionCells
open Canon (MultiSimplex)
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- The class of whiskering the first arrow of a composable pair of arrows by the second. -/
theorem CompSpan.homMk_whiskerFst_swap {m : ℕ} {A B D : NUpleSimplicialSpace.{0} (m + 2)}
    (s : CompSpan A B D) (hD : IsCompleteNFoldSegal D) {a a' : A.Obj} {b b' : B.Obj}
    {d d' : D.Obj} (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (u : (s.apex.homSpace τ.pt τ'.pt).Obj) {q : (A.homSpace a a').Obj}
    {k : (B.homSpace b b').Obj} {r : (D.homSpace d d').Obj}
    (h₁ : objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u = q)
    (h₂ : objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u = k)
    (h₃ : objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u = r) :
    hoCat.homMk ((s.swap.whiskerFst τ.swap τ'.swap (hoCat.mk k)).obj (hoCat.mk q)).as =
      hoCat.homMk r := by
  subst h₁ h₂ h₃
  obtain ⟨sw⟩ := s.nonempty_comp_swap τ τ'
  exact homMk_eq_of_iso hD (sw.app (hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq)
      u), hoCat.mk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u)) ≪≫
    (spanCompIso (isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq)
      (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq)).app (hoCat.mk u))

/-- The class of whiskering an arrow between arrows by an identity and then acting. -/
theorem homMk_moduleAction_obj {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {a a' : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {d d' c : (X.homSpace x z).Obj}
    (τ : (arrowSpan hX x y z).Point a b d) (τ' : (arrowSpan hX x y z).Point a' b d')
    (u : ((X.compSpace x y z).homSpace τ.pt τ'.pt).Obj) {q : ((X.homSpace x y).homSpace a a').Obj}
    {r : ((X.homSpace x z).homSpace d d').Obj}
    (h₁ : objMap (homSpaceMapOfEq (X.compFirst x y z) τ.fst_eq τ'.fst_eq) u = q)
    (h₂ : objMap (homSpaceMapOfEq (X.compSecond x y z) τ.snd_eq τ'.snd_eq) u =
      (X.homSpace y z).idHom b)
    (h₃ : objMap (homSpaceMapOfEq (X.compComposite x y z) τ.third_eq τ'.third_eq) u = r)
    (e : hoCat ((X.homSpace x z).homSpace d' c)) :
    hoCat.homMk ((moduleAction hX (isCompleteNFoldSegal_homSpace hX x z) τ τ' e).obj
      (hoCat.mk q)).as = hoCat.homMk r ≫ hoCat.homMk e.as := by
  refine (homMk_compFunctor_obj (n := n) (isCompleteNFoldSegal_homSpace hX x z)
    (((arrowSpan hX x y z).swap.whiskerFst τ.swap τ'.swap
      (hoCat.mk ((X.homSpace y z).idHom b))).obj (hoCat.mk q)) e).trans
    (congrArg (· ≫ hoCat.homMk e.as) ?_)
  exact (arrowSpan hX x y z).homMk_whiskerFst_swap (isCompleteNFoldSegal_homSpace hX x z) τ τ'
    u h₁ h₂ h₃

/-- **The class at an image.** -/
theorem homMk_moduleAction_image {n : ℕ} {S X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (f : S ⟶ X) {x y z : S.Obj}
    (w w' : (S.compSpace x y z).Obj) {a a' : (S.homSpace x y).Obj}
    {b : (S.homSpace y z).Obj} {d d' : (S.homSpace x z).Obj}
    (wa : objMap (S.compFirst x y z) w = a)
    (wb : objMap (S.compSecond x y z) w = b)
    (wd : objMap (S.compComposite x y z) w = d)
    (wa' : objMap (S.compFirst x y z) w' = a')
    (wb' : objMap (S.compSecond x y z) w' = b)
    (wd' : objMap (S.compComposite x y z) w' = d')
    (u : ((S.compSpace x y z).homSpace w w').Obj)
    {q : ((S.homSpace x y).homSpace a a').Obj}
    {r : ((S.homSpace x z).homSpace d d').Obj}
    (ua : objMap (homSpaceMapOfEq (S.compFirst x y z) wa wa') u = q)
    (ub : objMap (homSpaceMapOfEq (S.compSecond x y z) wb wb') u =
      (S.homSpace y z).idHom b)
    (ud : objMap (homSpaceMapOfEq (S.compComposite x y z) wd wd') u = r)
    {A A' : (X.homSpace (objMap f x) (objMap f y)).Obj}
    {B : (X.homSpace (objMap f y) (objMap f z)).Obj}
    {D D' E : (X.homSpace (objMap f x) (objMap f z)).Obj}
    (hA : objMap (homSpaceMap f x y) a = A) (hA' : objMap (homSpaceMap f x y) a' = A')
    (hD : objMap (homSpaceMap f x z) d = D) (hD' : objMap (homSpaceMap f x z) d' = D')
    (hB : objMap (homSpaceMap f y z) b = B)
    (τ : SpanPoint (X.compFirst (objMap f x) (objMap f y) (objMap f z))
      (X.compSecond (objMap f x) (objMap f y) (objMap f z))
      (X.compComposite (objMap f x) (objMap f y) (objMap f z)) A B D)
    (τ' : SpanPoint (X.compFirst (objMap f x) (objMap f y) (objMap f z))
      (X.compSecond (objMap f x) (objMap f y) (objMap f z))
      (X.compComposite (objMap f x) (objMap f y) (objMap f z)) A' B D')
    (hτ : τ.pt = objMap (compSpaceMap f x y z) w)
    (hτ' : τ'.pt = objMap (compSpaceMap f x y z) w')
    {Q : ((X.homSpace (objMap f x) (objMap f y)).homSpace A A').Obj}
    {R : ((X.homSpace (objMap f x) (objMap f z)).homSpace D D').Obj}
    (hQ : objMap (homSpaceMapOfEq (homSpaceMap f x y) hA hA') q = Q)
    (hR : objMap (homSpaceMapOfEq (homSpaceMap f x z) hD hD') r = R)
    (e' : hoCat ((X.homSpace (objMap f x) (objMap f z)).homSpace D' E)) :
    hoCat.homMk ((moduleAction hX
        (isCompleteNFoldSegal_homSpace hX (objMap f x) (objMap f z)) τ τ' e').obj
          (hoCat.mk Q)).as =
      hoCat.homMk R ≫ hoCat.homMk e'.as := by
  obtain ⟨pt, e₁, e₂, e₃⟩ := τ
  obtain ⟨pt', e₁', e₂', e₃'⟩ := τ'
  subst hτ hτ' hA hA' hB hD hD' hQ hR ua ud
  refine homMk_moduleAction_obj hX ⟨_, e₁, e₂, e₃⟩ ⟨_, e₁', e₂', e₃'⟩
    (objMap (homSpaceMap (compSpaceMap f x y z) w w') u) ?_ ?_ ?_ _
  · exact congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square
      (compSpaceMap_comp_compFirst f x y z) rfl rfl wa wa' e₁ e₁' rfl rfl)
  · refine (congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square
      (compSpaceMap_comp_compSecond f x y z) rfl rfl wb wb' e₂ e₂' rfl rfl)).trans ?_
    exact (congrArg (objMap (homSpaceMap (homSpaceMap f y z) b b)) ub).trans
      (objMap_homSpaceMap_idHom _ b)
  · exact congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square
      (compSpaceMap_comp_compComposite f x y z) rfl rfl wd wd' e₃ e₃' rfl rfl)

/-- Whiskering by an arrow read as a left adjoint, then acting by its counit, is an equivalence,
at named images. -/
theorem isEquivalence_moduleAction_read {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (σ : S ⟶ X) {x z : S.Obj} {l v : (S.homSpace x z).Obj}
    {g : (S.homSpace z x).Obj} {t : (S.homSpace x x).Obj} {w : (S.compSpace x x z).Obj}
    (wa : objMap (S.compFirst x x z) w = t) (wb : objMap (S.compSecond x x z) w = l)
    (wd : objMap (S.compComposite x x z) w = v) {act : ((S.homSpace x z).homSpace v l).Obj}
    (adj : Bicategory.Adjunction ((readHom hX σ x z).obj (hoCat.mk l))
      ((readHom hX σ z x).obj (hoCat.mk g)))
    (ψ : (readHom hX σ x x).obj (hoCat.mk t) ≅
      (readHom hX σ x z).obj (hoCat.mk l) ≫ (readHom hX σ z x).obj (hoCat.mk g))
    (h : (readHom hX σ x z).map (hoCat.homMk act) = (readIso hX σ w wa wb wd).hom ≫
      ψ.hom ▷ (readHom hX σ x z).obj (hoCat.mk l) ≫ (α_ _ _ _).hom ≫
        (readHom hX σ x z).obj (hoCat.mk l) ◁ adj.counit ≫ (ρ_ _).hom)
    {T : (X.homSpace (objMap σ x) (objMap σ x)).Obj}
    {U P : (X.homSpace (objMap σ x) (objMap σ z)).Obj}
    (hT : objMap (homSpaceMap σ x x) t = T) (hU : objMap (homSpaceMap σ x z) l = U)
    (hP : objMap (homSpaceMap σ x z) v = P)
    (τ' : SpanPoint (X.compFirst (objMap σ x) (objMap σ x) (objMap σ z))
      (X.compSecond (objMap σ x) (objMap σ x) (objMap σ z))
      (X.compComposite (objMap σ x) (objMap σ x) (objMap σ z)) T U P)
    (hτ : τ'.pt = objMap (compSpaceMap σ x x z) w)
    {y : (X.homSpace (objMap σ x) (objMap σ x)).Obj}
    {p : (X.homSpace (objMap σ x) (objMap σ z)).Obj}
    (τ : SpanPoint (X.compFirst (objMap σ x) (objMap σ x) (objMap σ z))
      (X.compSecond (objMap σ x) (objMap σ x) (objMap σ z))
      (X.compComposite (objMap σ x) (objMap σ x) (objMap σ z)) y U p) :
    (moduleAction hX (isCompleteNFoldSegal_homSpace hX (objMap σ x) (objMap σ z)) τ τ'
      (hoCat.mk (X := (X.homSpace (objMap σ x) (objMap σ z)).homSpace P U)
        (objMap (homSpaceMapOfEq (homSpaceMap σ x z) hP hU) act))).IsEquivalence := by
  obtain ⟨pt, e₁, e₂, e₃⟩ := τ'
  subst hτ hT hU hP
  exact isEquivalence_whisker_read hX σ wa wb wd adj ψ h τ

variable {X : NUpleSimplicialSpace.{0} 3} (f : adjunctionShape ⟶ X)
  {wt : (adjunctionShape.compSpace one one two).Obj}
  (hwt : witnessCell (K := op (zeroIndex 2)) wt = triCell 0 2 3 (by decide) (by decide))

include hwt in
/-- **The image of the witness is the row of the module of the adjunction.** -/
theorem isRow_moduleWitness {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1)
    (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1) :
    IsRow (S := rightModuleCells₂)
      ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ f))
      (compsSpan (objMap f one) (objMap f one) (objMap f two)) W
      (objMap (compSpaceMap f one one two) wt) := by
  let μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X :=
    (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ f)
  have hW : IsOver μ ![objMap f one, objMap f one, objMap f two] W :=
    isOver_of_objectsOf (isOver_objectsOf_adjunction f) W fun i => by
      fin_cases i
      exacts [(if_neg (hW₀.trans_ne (by decide))).symm, (if_neg (hW₁.trans_ne (by decide))).symm,
        (if_pos hW₂).symm]
  obtain ⟨p, hp⟩ := exists_isRow μ (compsSpan (objMap f one) (objMap f one) (objMap f two)) W hW
  have htri := cubeValue_moduleWitness f hW₀ hW₁ hW₂ hl₀ hl₁
  have hend := cellEnd_cubeValue μ (compsSpan (objMap f one) (objMap f one) (objMap f two)) W hp.1
  have hred : ∀ e, cellEnd X e (imageCell f (triCell 0 2 3 (by decide) (by decide))) =
      objVertex X (![objMap f one, objMap f one, objMap f two] e) (op (zeroIndex 2)) := fun e =>
    (congrArg (cellEnd X e) htri.symm).trans ((cellEnd_natural X e _ _).trans
      ((congrArg _ (hend e)).trans (map_objVertex X _ _)))
  let h₀ := fun e => (SplitColimits.cellEnd_triCell 0 2 3 (by decide) (by decide) e).trans
    (congrArg (fun o => objVertex adjunctionShape o _)
      (show ![one, two, one, two, one] (![0, 2, 3] e) = ![one, one, two] e by fin_cases e <;> rfl))
  have hpσ : p = objMap (compSpaceMap f one one two) wt :=
    (hp.eq_witnessAt μ fun e => (congrArg (cellEnd X e) htri).trans (hred e)).trans
      ((SplitColimits.witnessAt_congr htri _ hred).trans
        (SplitColimits.objMap_compSpaceMap_of_witnessCell f hasConstantPaths wt _ hwt h₀ hred).symm)
  exact hpσ ▸ hp

end HigherFusion

end
