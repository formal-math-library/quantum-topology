/-
Homomorphism data lifted along an equivalence on categories of 1-cells.
-/
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# The lifted homomorphism data

The cells `ω`, `γ`, `δ` over those of `G` are natural, so the lift of `G` along `H` is
homomorphism data (`MonoidalHomomorphismData.liftData`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

/-- The image of a square under a lift lies over its image. -/
theorem CategoryTheory.Pseudofunctor.Ends.overCell_mapSquare {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {D : Type u₂} [Bicategory.{w₂, v₂} D] {C : Type u₃} [Bicategory.{w₃, v₃} C] {F : A ⥤ᵖ D}
    {G : C ⥤ᵖ D} [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Pseudofunctor.Ends F G)
    {a b c d : C} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    F.OverCell (F.compOver (E.square p) (E.square x')) (F.compOver (E.square x) (E.square q))
      (G.mapSquare n).hom (E.lift.mapSquare n).hom :=
  (E.overCell_mapComp p x').inv.comp ((E.overCell_map₂ n.hom).comp (E.overCell_mapComp x q))

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {T : TensorAssociator N}
  {U : TensorUnit S} {U' : TensorUnit S'} {V : TensorUnit T}
  {H : MonoidalHomomorphismData U U'} {G : MonoidalHomomorphismData V U'}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor G.toPseudofunctor)

/-- The square under the source of an associativity cell of the lift. -/
abbrev assocSourceOver (a b c : N) :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c)))
    (H.toPseudofunctor.compOver (χSquareOver E (T.tensorObj a b) c) (E.square (T.assocApp a b c)))

/-- The square under the target of an associativity cell of the lift. -/
abbrev assocTargetOver (a b c : N) :=
  H.toPseudofunctor.compOver (H.ωSquareAt (E.app a) (E.app b) (E.app c))
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.toPseudofunctor.idOver (E.app a)) (χSquareOver E b c))
      (χSquareOver E a (T.tensorObj b c)))

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A nested tensored end of chosen ends is an equivalence. -/
theorem isEquivalence_assocEnd (a b c : N) :
    Bicategory.IsEquivalence (H.tensorEnd (H.tensorEnd (E.app a) (E.app b)) (E.app c)) :=
  isEquivalence_tensorEnd (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
    (E.isEquivalence c)

/-- The associativity cell over that of `G`. -/
def liftω (a b c : N) : TensorComparison.AssocCell (liftχ E) a b c :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_assocEnd E a b c) (assocSourceOver E a b c)
    (assocTargetOver E a b c) (G.ω a b c)

/-- The associativity cell lies over that of `G`. -/
theorem overCell_liftω (a b c : N) :
    H.toPseudofunctor.OverCell (assocSourceOver E a b c) (assocTargetOver E a b c)
      (G.ω a b c).hom (liftω E a b c).hom :=
  H.toPseudofunctor.overCell_reflect₂ (isEquivalence_assocEnd E a b c) _ _ _

/-- The associativity cells of the lift are natural. -/
theorem liftω_naturality : TensorComparison.AssocCellNatural (liftχ E) (liftω E) := by
  intro A B C A' B' C' f g h
  exact Pseudofunctor.OverCell.unique (isEquivalence_assocEnd E A B C)
    (((overCell_liftω E A' B' C').whiskerLeft _).comp
      (Pseudofunctor.OverCell.pasteNat (overCell_assocNat (E.square f) (E.square g) (E.square h))
        (Pseudofunctor.OverCell.pasteNat
          (overCell_tensorNat (Pseudofunctor.OverCell.idNat (E.square f)) (overCell_liftχNat E g h))
          (overCell_liftχNat E f (T.tensorHom g h)))))
    ((Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (overCell_liftχNat E f g) (Pseudofunctor.OverCell.idNat (E.square h)))
        (Pseudofunctor.OverCell.pasteNat (overCell_liftχNat E (T.tensorHom f g) h)
          (E.overCell_mapSquare (T.assocNat f g h)))).comp
      ((overCell_liftω E A B C).whiskerRight _))
    (G.ω_naturality f g h)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A tensored end of the unit comparison and a chosen end is an equivalence. -/
theorem isEquivalence_leftUnitEnd (a : N) :
    Bicategory.IsEquivalence (H.tensorEnd H.ι.hom (E.app a)) :=
  isEquivalence_tensorEnd ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ (E.isEquivalence a)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A tensored end of a chosen end and the unit comparison is an equivalence. -/
theorem isEquivalence_rightUnitEnd (a : N) :
    Bicategory.IsEquivalence (H.tensorEnd (E.app a) H.ι.hom) :=
  isEquivalence_tensorEnd (E.isEquivalence a) ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩

/-- The square under the composite in a left unit cell of the lift. -/
abbrev leftUnitOver (a : N) :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (ιSquareOver E) (H.toPseudofunctor.idOver (E.app a)))
    (H.toPseudofunctor.compOver (χSquareOver E V.unit a) (E.square (V.lApp a)))

/-- The square under the composite in a right unit cell of the lift. -/
abbrev rightUnitOver (a : N) :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (H.toPseudofunctor.idOver (E.app a)) (ιSquareOver E))
    (H.toPseudofunctor.compOver (χSquareOver E a V.unit) (E.square (V.rApp a)))

/-- The left unit cell over that of `G`. -/
def liftγ (a : N) : TensorComparison.LeftUnitCell (liftχ E) (liftιApp E) a :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_leftUnitEnd E a) (γSquareAt (E.app a))
    (leftUnitOver E a) (G.γ a)

/-- The left unit cell lies over that of `G`. -/
theorem overCell_liftγ (a : N) :
    H.toPseudofunctor.OverCell (γSquareAt (E.app a)) (leftUnitOver E a) (G.γ a).hom
      (liftγ E a).hom :=
  H.toPseudofunctor.overCell_reflect₂ (isEquivalence_leftUnitEnd E a) _ _ _

/-- The right unit cell over that of `G`. -/
def liftδ (a : N) : TensorComparison.RightUnitCell (liftχ E) (liftιApp E) a :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_rightUnitEnd E a) (rightUnitOver E a)
    (δEndSquareAt (E.app a)) (G.δ a)

/-- The right unit cell lies over that of `G`. -/
theorem overCell_liftδ (a : N) :
    H.toPseudofunctor.OverCell (rightUnitOver E a) (δEndSquareAt (E.app a)) (G.δ a).hom
      (liftδ E a).hom :=
  H.toPseudofunctor.overCell_reflect₂ (isEquivalence_rightUnitEnd E a) _ _ _

/-- The naturality cell at the unit lies over that of `G`. -/
theorem overCell_unitNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver H.ι.hom) (ιSquareOver E))
      (H.toPseudofunctor.compOver (ιSquareOver E) (E.square (𝟙 V.unit)))
      (λ_ G.ι.hom ≪≫ (ρ_ G.ι.hom).symm ≪≫ whiskerLeftIso G.ι.hom (G.mapId V.unit).symm).hom
      (λ_ (liftιApp E) ≪≫ (ρ_ (liftιApp E)).symm ≪≫
        whiskerLeftIso (liftιApp E) (E.lift.mapId V.unit).symm).hom :=
  (Pseudofunctor.OverCell.leftUnitor_hom _).comp <|
    (Pseudofunctor.OverCell.rightUnitor_inv _).comp ((E.overCell_mapId V.unit).inv.whiskerLeft _)

/-- The left unit cells of the lift are natural. -/
theorem liftγ_naturality :
    TensorComparison.LeftUnitCellNatural (liftχ E) (liftιApp E) (liftγ E) := by
  intro A A' f
  exact Pseudofunctor.OverCell.unique (isEquivalence_leftUnitEnd E A)
    (((overCell_liftγ E A').whiskerLeft _).comp
      (Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (overCell_unitNat E) (Pseudofunctor.OverCell.idNat (E.square f)))
        (Pseudofunctor.OverCell.pasteNat (overCell_liftχNat E (𝟙 V.unit) f)
          (E.overCell_mapSquare (V.lNat f)))))
    ((overCell_lNat (E.square f)).comp ((overCell_liftγ E A).whiskerRight _))
    (G.γ_naturality f)

/-- The right unit cells of the lift are natural. -/
theorem liftδ_naturality :
    TensorComparison.RightUnitCellNatural (liftχ E) (liftιApp E) (liftδ E) := by
  intro A A' f
  exact Pseudofunctor.OverCell.unique (isEquivalence_rightUnitEnd E A)
    (((overCell_liftδ E A').whiskerLeft _).comp (overCell_rNat (E.square f)))
    ((Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (Pseudofunctor.OverCell.idNat (E.square f)) (overCell_unitNat E))
        (Pseudofunctor.OverCell.pasteNat (overCell_liftχNat E f (𝟙 V.unit))
          (E.overCell_mapSquare (V.rNat f)))).comp ((overCell_liftδ E A).whiskerRight _))
    (G.δ_naturality f)

/-- The lift of the homomorphism data `G`. -/
def liftData : MonoidalHomomorphismData V U where
  toPseudofunctor := E.lift
  χ := liftχEquivalence E
  ι := liftιEquivalence E
  ω := liftω E
  ω_naturality := liftω_naturality E
  γ := liftγ E
  γ_naturality := liftγ_naturality E
  δ := liftδ E
  δ_naturality := liftδ_naturality E

end CategoryTheory.Bicategory.MonoidalHomomorphismData

end
