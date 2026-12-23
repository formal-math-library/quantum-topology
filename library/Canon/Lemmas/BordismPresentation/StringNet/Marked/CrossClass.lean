import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossValue
import Canon.Lemmas.BordismPresentation.StringNet.Marked.NormalEquiv

/-!
# The class of a normal form with a loop round a vertex

On a surface with marked points let the edges and the faces have the values that they have when a
loop runs round the vertex `p`. Then the class of these values is that of the normal form with the
loop operator at `p`.

## Main results

* `BordismPresentation.StringNets.sidesValue_discCornerValue`
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource walk boundaryWord)

universe w v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {o : _root_.StringNet.Orientation M}
  {Y : F → Option (Center C)}

omit [Preadditive C] in
/-- A value that is bent at the strand from the marked point of its face, bent back. -/
theorem discLineMap_bend_of_heq (f : F) {W : List (C × Bool)} (v : discSource (Y f) ⟶ lineObj W)
    (φ : 𝟙_ C ⟶ lineObj (oppositeLine (markLine (discColour Y) f) ++ W))
    (h : HEq φ (bendDisc (Y f) v)) :
    (discLineMap (Y f) ≫ castLine (markLine_discColour f).symm) ≫
      linePairing.bend (markLine (discColour Y) f) rfl φ = v := by
  have ht : ∀ y : Option (Center C), discTarget y (lineObj W) =
      lineObj (oppositeLine (discLine y) ++ W) := by
    rintro (_ | y) <;> rfl
  have key : ∀ (B : List (C × Bool)) (hB : B = discLine (Y f))
      (φ : 𝟙_ C ⟶ lineObj (oppositeLine B ++ W)), HEq φ (bendDisc (Y f) v) →
      (discLineMap (Y f) ≫ castLine hB.symm) ≫ linePairing.bend B rfl φ = v := by
    rintro _ rfl φ h
    have e : φ = bendDisc (Y f) v ≫ eqToHom (ht (Y f)) :=
      eq_of_heq (h.trans (comp_eqToHom_heq _ _).symm)
    rw [e]
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans
      ((discLineMap_bend (Y f) v rfl (ht (Y f))).trans (Category.comp_id v))
  exact key _ (markLine_discColour f) φ h

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The class of the values with a loop round a vertex** is given by the loop operator. -/
theorem sidesValue_discCornerValue (p : V) (A : C) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
    (φ : ∀ f, 𝟙_ C ⟶ lineObj (oppositeLine (markLine (discColour Y) f) ++
      (walk M (base.1 f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))))
    (hφ : ∀ f, HEq (φ f) (bendDisc (Y f) (discCornerValue o base.1 p A X f (Y f) (ψ f)))) :
    sidesValue o (lineClass k base Y) (crossLine o p A X)
        (fun e => oppositeLine (crossLine o p A X e))
        (fun e => linePairing.cup (oppositeLine (crossLine o p A X e)))
        (fun f => linePairing.bend (markLine (discColour Y) f) rfl (φ f)) =
      _root_.StringNet.extendedLoops k M o base.1 Y (_root_.StringNet.loopAt p A)
        (_root_.StringNet.extendedMk k M o base.1 Y X ψ) := by
  refine Eq.trans ?_ (extendedLoops_loopAt_mk o base.1 k Y p A X ψ).symm
  exact congrArg (_root_.StringNet.extendedMk k M o base.1 Y _) (funext fun f =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (discLineMap_bend_of_heq f _ (φ f) (hφ f))))

end BordismPresentation.StringNets
