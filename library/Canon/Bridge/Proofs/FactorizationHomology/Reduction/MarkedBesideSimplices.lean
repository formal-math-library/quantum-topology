/-
The tensor product beside the marked plane read off the gauged map.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedActionSimplices

/-!
# The simplices beside the marked plane

When the morphism of forgetting the marked plane after multiplying beside it is prescribed by the
composite of the prescriptions of its factors, and the same holds of its other factorization, the
two triangles go to the tensor product beside the module.

* `PiecesPseudo.prescribed_congr`: prescriptions at equal morphisms.
* `inv_comp_of_square_eq`: the quotient of two composites.
* `sendsMulBesideMarkedToTensor_gauged`: the two triangles.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections)

/-- A prescription at a morphism is one at an equal morphism. -/
theorem prescribed_congr {Std : Set (FamPseudoOn.markedMap hV).Prescription} {m n : ℕ}
    {c : Fin m → Bool} {d : Fin n → Bool}
    {f f' : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    (e : f = f') {R : piecesValue A c ⟶ piecesValue A d} {a : (P.val c d).obj ⟨f⟩ ⟶ R}
    (h : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge f) =
      P.replacement hV rfl rfl f R a) :
    (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge f') =
      P.replacement hV rfl rfl f' R (eqToHom (by subst e; rfl) ≫ a) := by
  subst e
  exact h.trans (congrArg (P.replacement hV rfl rfl f R) (Category.id_comp a).symm)

end PiecesPseudo

/-- The quotient of two composites whose targets are identified. -/
theorem inv_comp_of_square_eq {𝒞 : Type*} [Groupoid 𝒞] {o o' u v v' : 𝒞} {t : o' ⟶ o}
    {t' : o ⟶ o'} {c : o ⟶ u} {d : u ⟶ v} {h : v ⟶ v'} {c' : o' ⟶ v'} (ht : t ≫ t' = 𝟙 o')
    (H : c ≫ d ≫ h = t' ≫ c') : Groupoid.inv (t ≫ c ≫ d) ≫ c' = h := by
  rw [show c' = t ≫ c ≫ d ≫ h by rw [H, reassoc_of% ht]]
  simp [Groupoid.inv_eq_inv]

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  {P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} (SquareZero.sideValue A M)}

/-- **The triangles beside the marked plane go to the tensor product.** -/
theorem sendsMulBesideMarkedToTensor_gauged
    (hV : P.toMarkedPseudo.HasMarkedProjections)
    {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std)
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    {l m m' n : ℕ} {cl : Fin l → Bool} {cm : Fin m → Bool} {cm' : Fin m' → Bool}
    {cn : Fin n → Bool}
    {f : coveringClass.{w + 1}.pieces markedPiece cl ⟶ coveringClass.pieces markedPiece cm}
    {g : coveringClass.{w + 1}.pieces markedPiece cm ⟶ coveringClass.pieces markedPiece cn}
    {f' : coveringClass.{w + 1}.pieces markedPiece cl ⟶ coveringClass.pieces markedPiece cm'}
    {g' : coveringClass.{w + 1}.pieces markedPiece cm' ⟶ coveringClass.pieces markedPiece cn}
    (e : f ≫ g = f' ≫ g')
    (hX : triple M A A = piecesValue (SquareZero.sideValue A M) cl)
    (hY : pair M A = piecesValue (SquareZero.sideValue A M) cm)
    (hW : pair A A = piecesValue (SquareZero.sideValue A M) cm')
    (hZ : single A = piecesValue (SquareZero.sideValue A M) cn)
    {a : (P.val cl cm).obj ⟨f⟩ ⟶ (CellMap.readHom hX hY).obj (actionTensorHom A M hA)}
    {b : (P.val cm cn).obj ⟨g⟩ ⟶ (CellMap.readHom hY hZ).obj (Hom.proj (pair M A) 1)}
    {a' : (P.val cl cm').obj ⟨f'⟩ ⟶ (CellMap.readHom hX hW).obj (Hom.tripleSndThd M A A)}
    {b' : (P.val cm' cn).obj ⟨g'⟩ ⟶ (CellMap.readHom hW hZ).obj (tensorHom A hA)}
    (e' : (CellMap.readHom hX hY).obj (actionTensorHom A M hA) ≫
        (CellMap.readHom hY hZ).obj (Hom.proj (pair M A) 1) =
      (CellMap.readHom hX hW).obj (Hom.tripleSndThd M A A) ≫
        (CellMap.readHom hW hZ).obj (tensorHom A hA))
    (heq : P.comp f g (f ≫ g) rfl ≫ hcomp a b ≫ eqToHom e' =
      eqToHom (by rw [e]) ≫ P.comp f' g' (f' ≫ g') rfl ≫ hcomp a' b')
    (h₁ : (FamPseudoOn.markedMap hV).prescribed Std (PiecesPseudo.piecesEdge f) =
      P.replacement hV rfl rfl f _ a)
    (h₂ : (FamPseudoOn.markedMap hV).prescribed Std (PiecesPseudo.piecesEdge g) =
      P.replacement hV rfl rfl g _ b)
    (h₃ : (FamPseudoOn.markedMap hV).prescribed Std (PiecesPseudo.piecesEdge f') =
      P.replacement hV rfl rfl f' _ a')
    (h₄ : (FamPseudoOn.markedMap hV).prescribed Std (PiecesPseudo.piecesEdge g') =
      P.replacement hV rfl rfl g' _ b')
    (h₅ : (FamPseudoOn.markedMap hV).prescribed Std (PiecesPseudo.piecesEdge (f ≫ g)) =
      P.replacement hV rfl rfl (f ≫ g) _ (P.comp f g (f ≫ g) rfl ≫ hcomp a b))
    (hlifts : IsMulBesideLifts
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam cl))
        (Y := wideObj (markedFam cm)) (Z := wideObj (markedFam cn)) f g (Path.refl _)).simplex
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam cl))
        (Y := wideObj (markedFam cm')) (Z := wideObj (markedFam cn)) f' g'
          (Path.refl _)).simplex) :
    SendsMulBesideMarkedToTensor
      ((Disk2MkdOp.{w + 1}).ι ≫ ((FamPseudoOn.markedMap hV).gauged hStd).toHom) A M := by
  refine ⟨⟨_, hlifts.1.mem_disk2MkdOp⟩, ⟨_, hlifts.2.mem_disk2MkdOp⟩, hlifts, Eq.mpr (congr (congrArg (PrOp.IsTensorBeside A M)
    (P.gauged_app_partTriangle hV hStd rfl rfl rfl (Path.refl (f ≫ g)) h₁ h₂ h₅))
    (P.gauged_app_partTriangle hV hStd rfl rfl rfl (Path.refl (f' ≫ g')) h₃ h₄
      (P.prescribed_congr hV e h₅))) ?_⟩
  refine isTensorBeside_read hA hX hY hW hZ rfl e' ?_ ?_
  · exact (P.readCell_refl _ _ _ _ _).trans (Groupoid.inv_comp _)
  · exact (P.readCell_refl _ _ _ _ _).trans
      (inv_comp_of_square_eq (eqToHom_trans _ _) heq)

end FactorizationHomology.Bridge

end
