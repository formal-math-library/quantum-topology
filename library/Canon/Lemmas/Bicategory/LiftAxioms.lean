/-
The axioms of a monoidal homomorphism lifted along a monoidal equivalence.
-/
import Canon.Lemmas.Bicategory.LiftHomomorphismData

/-!
# The lifted axioms

If `G` and `H` satisfy (HTA1) or (HTA2), so does the lift of `G` along `H`
(`MonoidalHomomorphismData.liftData_hta1`, `MonoidalHomomorphismData.liftData_hta2`): the squares
of either axiom for the lift lie over those for `G`, and the pentagonator and the middle
2-unitor over those of the target.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

/-- The comparison of three composites of a lift lies over that of the lifted homomorphism. -/
theorem CategoryTheory.Pseudofunctor.Ends.overCell_mapComp₃ {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {D : Type u₂} [Bicategory.{w₂, v₂} D] {C : Type u₃} [Bicategory.{w₃, v₃} C] {F : A ⥤ᵖ D}
    {G : C ⥤ᵖ D} [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Pseudofunctor.Ends F G)
    {a b c d : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    F.OverCell (E.square (p ≫ q ≫ r))
      (F.compOver (E.square p) (F.compOver (E.square q) (E.square r)))
      (G.mapComp₃ p q r).hom (E.lift.mapComp₃ p q r).hom :=
  (E.overCell_mapComp p (q ≫ r)).comp ((E.overCell_mapComp q r).whiskerLeft _)

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {N : Type u₃} [Bicategory.{w₃, v₃} N]

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {T : TensorAssociator N}
  {U : TensorUnit S} {U' : TensorUnit S'} {V : TensorUnit T}
  {H : MonoidalHomomorphismData U U'} {G : MonoidalHomomorphismData V U'}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor G.toPseudofunctor)

/-- The square under a tensored end of the lift. -/
abbrev endOver {P Q : M'} {P₀ Q₀ : M} {a b : N} {i : P ⟶ H.obj P₀} {j : Q ⟶ H.obj Q₀}
    {x : P ⟶ G.obj a} {X : P₀ ⟶ E.obj a} {y : Q ⟶ G.obj b} {Y : Q₀ ⟶ E.obj b}
    (nx : x ≫ E.app a ≅ i ≫ H.map X) (ny : y ≫ E.app b ≅ j ≫ H.map Y) :=
  H.toPseudofunctor.compOver (H.tensorSquare nx ny) (χSquareOver E a b)

section Squares

variable {p q p' q' r s r' s' : M'} {P Q P' Q' : M} {a b a' b' : N}
  {i : p ⟶ H.obj P} {j : q ⟶ H.obj Q} {i' : p' ⟶ H.obj P'} {j' : q' ⟶ H.obj Q'}
  {x : p ⟶ G.obj a} {X : P ⟶ E.obj a} {nx : x ≫ E.app a ≅ i ≫ H.map X}
  {y : q ⟶ G.obj b} {Y : Q ⟶ E.obj b} {ny : y ≫ E.app b ≅ j ≫ H.map Y}
  {x' : p' ⟶ G.obj a'} {X' : P' ⟶ E.obj a'} {nx' : x' ≫ E.app a' ≅ i' ≫ H.map X'}
  {y' : q' ⟶ G.obj b'} {Y' : Q' ⟶ E.obj b'} {ny' : y' ≫ E.app b' ≅ j' ≫ H.map Y'}
  {u : p ⟶ p'} {U₀ : P ⟶ P'} {nu : u ≫ i' ≅ i ≫ H.map U₀}
  {v : q ⟶ q'} {V₀ : Q ⟶ Q'} {nv : v ≫ j' ≅ j ≫ H.map V₀}

/-- A tensored square of the lift lies over a tensored square. -/
theorem overCell_liftTensorSquare {f : a ⟶ a'} {g : b ⟶ b'} {σ : u ≫ x' ≅ x ≫ G.map f}
    {σ' : U₀ ≫ X' ≅ X ≫ E.liftMap f} {τ : v ≫ y' ≅ y ≫ G.map g}
    {τ' : V₀ ≫ Y' ≅ Y ≫ E.liftMap g}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nu nx')
      (H.toPseudofunctor.compOver nx (E.square f)) σ.hom σ'.hom)
    (h' : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nv ny')
      (H.toPseudofunctor.compOver ny (E.square g)) τ.hom τ'.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nu nv) (endOver E nx' ny'))
      (H.toPseudofunctor.compOver (endOver E nx ny) (E.square (T.tensorHom f g)))
      (G.tensorSquare σ τ).hom ((liftData E).tensorSquare σ' τ').hom :=
  Pseudofunctor.OverCell.pasteNat (overCell_tensorNat h h') (overCell_liftχNat E f g)

variable (nx ny) in
/-- A comparison of tensored ends of the lift lies over one. -/
theorem overCell_liftTensorEndIso {x₂ : p ⟶ G.obj a} {X₂ : P ⟶ E.obj a}
    {nx₂ : x₂ ≫ E.app a ≅ i ≫ H.map X₂} {y₂ : q ⟶ G.obj b} {Y₂ : Q ⟶ E.obj b}
    {ny₂ : y₂ ≫ E.app b ≅ j ≫ H.map Y₂} {t : x ≅ x₂} {t' : y ≅ y₂} {t₀ : X ≅ X₂} {t₀' : Y ≅ Y₂}
    (h : H.toPseudofunctor.OverCell nx nx₂ t.hom t₀.hom)
    (h' : H.toPseudofunctor.OverCell ny ny₂ t'.hom t₀'.hom) :
    H.toPseudofunctor.OverCell (endOver E nx ny) (endOver E nx₂ ny₂)
      (G.tensorEndIso t t').hom ((liftData E).tensorEndIso t₀ t₀').hom :=
  (overCell_tensorHomIso h h').whiskerRight _

end Squares

/-- The square of an associativity cell of the lift lies over that of `G`. -/
theorem overCell_liftωSquare (a b c : N) :
    H.toPseudofunctor.OverCell (assocTargetOver E a b c)
      (H.toPseudofunctor.compOver
        (endOver E (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c)))
        (E.square (T.assocApp a b c)))
      (G.ωSquare a b c).hom ((liftData E).ωSquare a b c).hom :=
  (overCell_liftω E a b c).inv.comp (Pseudofunctor.OverCell.associator_inv _ _ _)

/-- An identity square of the lift lies over one. -/
theorem overCell_liftIdSquare (a : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app a))
        (H.toPseudofunctor.idOver (E.app a)))
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app a)) (E.square (𝟙 a)))
      (G.idSquare a).hom ((liftData E).idSquare a).hom :=
  (E.overCell_mapId a).inv.whiskerLeft _

/-- The comparison of the end of two identities of the lift lies over that of `G`. -/
theorem overCell_liftUnitEnd (a b : N) :
    H.toPseudofunctor.OverCell
      (endOver E (H.toPseudofunctor.idOver (E.app a)) (H.toPseudofunctor.idOver (E.app b)))
      (χSquareOver E a b) (G.unitEnd a b).hom ((liftData E).unitEnd a b).hom :=
  (overCell_tensorIdIso.whiskerRight _).comp (Pseudofunctor.OverCell.leftUnitor_hom _)

variable {p q r : M'} {P Q R : M} {a b c : N} {i : p ⟶ H.obj P} {j : q ⟶ H.obj Q}
  {k : r ⟶ H.obj R} {x : p ⟶ G.obj a} {X : P ⟶ E.obj a} (nx : x ≫ E.app a ≅ i ≫ H.map X)
  {y : q ⟶ G.obj b} {Y : Q ⟶ E.obj b} (ny : y ≫ E.app b ≅ j ≫ H.map Y)
  {z : r ⟶ G.obj c} {Z : R ⟶ E.obj c} (nz : z ≫ E.app c ≅ k ≫ H.map Z)

/-- An associativity square of the lift lies over one. -/
theorem overCell_liftωSquareAt :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt i j k) (endOver E nx (endOver E ny nz)))
      (H.toPseudofunctor.compOver (endOver E (endOver E nx ny) nz) (E.square (T.assocApp a b c)))
      (G.ωSquareAt x y z).hom ((liftData E).ωSquareAt X Y Z).hom :=
  Pseudofunctor.OverCell.conjSquare
    (Pseudofunctor.OverCell.pasteNat (overCell_assocNat nx ny nz).inv
      (overCell_liftωSquare E a b c))
    ((Pseudofunctor.OverCell.associator_inv _ _ _).comp
      (((overCell_tensorator _ _ _ _).comp
        (overCell_tensor (Pseudofunctor.OverCell.refl _)
          (Pseudofunctor.OverCell.rightUnitor_hom nz))).whiskerRight _))
    ((Pseudofunctor.OverCell.associator_inv _ _ _).comp
      (((overCell_tensorator _ _ _ _).comp
        (overCell_tensor (Pseudofunctor.OverCell.rightUnitor_hom nx)
          (Pseudofunctor.OverCell.refl _))).whiskerRight _))

/-- The square of a left unit cell of the lift lies over that of `G`. -/
theorem overCell_liftγSquare (a : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (γSquareAt (E.app a)) (H.toPseudofunctor.idOver (E.app a)))
      (H.toPseudofunctor.compOver
        (endOver E (ιSquareOver E) (H.toPseudofunctor.idOver (E.app a))) (E.square (V.lApp a)))
      (G.γSquare a).hom ((liftData E).γSquare a).hom :=
  (Pseudofunctor.OverCell.rightUnitor_hom _).comp <|
    (overCell_liftγ E a).comp (Pseudofunctor.OverCell.associator_inv _ _ _)

/-- The square of a right unit cell of the lift lies over that of `G`. -/
theorem overCell_liftδEndSquare (a : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (δEndSquareAt (E.app a)) (H.toPseudofunctor.idOver (E.app a)))
      (H.toPseudofunctor.compOver
        (endOver E (H.toPseudofunctor.idOver (E.app a)) (ιSquareOver E)) (E.square (V.rApp a)))
      (G.δEndSquare a).hom ((liftData E).δEndSquare a).hom :=
  (Pseudofunctor.OverCell.rightUnitor_hom _).comp <|
    (overCell_liftδ E a).inv.comp (Pseudofunctor.OverCell.associator_inv _ _ _)

/-- The mate of the right unit square of the lift lies over that of `G`. -/
theorem overCell_liftδSquare (a : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (δSquareAt (E.app a))
        (endOver E (H.toPseudofunctor.idOver (E.app a)) (ιSquareOver E)))
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app a))
        (E.square (V.rInvApp a)))
      (G.δSquare a).hom ((liftData E).δSquare a).hom :=
  Pseudofunctor.OverCell.mateSquare
    ((E.overCell_mapId _).inv.comp <| (E.overCell_map₂ _).comp (E.overCell_mapComp _ _))
    (overCell_rCounit (e₁ := E.app a)) (overCell_liftδEndSquare E a)

end

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {MN : MonoidalBicategory N}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  {G : MonoidalHomomorphismData MN.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor G.toPseudofunctor)

/-- The lift of data with (HTA1) along data with (HTA1) has (HTA1). -/
theorem liftData_hta1 (hG : G.HTA1 MN MB') (hH : H.HTA1 MB MB') :
    (liftData E).HTA1 MN MB := by
  refine (hta1_iff _).2 fun A B C D => ?_
  let ι₁ := H.toPseudofunctor.idOver (E.app A)
  let ι₂ := H.toPseudofunctor.idOver (E.app B)
  let ι₃ := H.toPseudofunctor.idOver (E.app C)
  let ι₄ := H.toPseudofunctor.idOver (E.app D)
  exact Pseudofunctor.OverCell.legsComm
    (isEquivalence_tensorEnd (isEquivalence_assocEnd E A B C) (E.isEquivalence D))
    (Pseudofunctor.OverCell.sqVPaste
      (overCell_liftTensorSquare E (overCell_liftωSquare E A B C) (overCell_liftIdSquare E D))
      (Pseudofunctor.OverCell.sqVPaste
        (overCell_liftωSquareAt E ι₁ (χSquareOver E B C) ι₄)
        (overCell_liftTensorSquare E (overCell_liftIdSquare E A) (overCell_liftωSquare E B C D))))
    (Pseudofunctor.OverCell.sqVPaste
      (Pseudofunctor.OverCell.conjSquare (overCell_liftωSquareAt E (χSquareOver E A B) ι₃ ι₄)
        (Pseudofunctor.OverCell.refl _)
        (overCell_liftTensorEndIso E _ _ (Pseudofunctor.OverCell.refl _)
          (overCell_liftUnitEnd E C D)))
      (Pseudofunctor.OverCell.conjSquare (overCell_liftωSquareAt E ι₁ ι₂ (χSquareOver E C D))
        (overCell_liftTensorEndIso E _ _ (overCell_liftUnitEnd E A B)
          (Pseudofunctor.OverCell.refl _))
        (Pseudofunctor.OverCell.refl _)))
    (overCell_pentagonator hH _ _ _ _)
    ((E.overCell_mapComp₃ _ _ _).inv.comp <|
      (E.overCell_map₂ _).comp (E.overCell_mapComp _ _))
    ((hta1_iff G).1 hG A B C D)

/-- The lift of data with (HTA2) along data with (HTA2) has (HTA2). -/
theorem liftData_hta2 (hG : G.HTA2 MN MB') (hH : H.HTA2 MB MB') :
    (liftData E).HTA2 MN MB := by
  refine (hta2_iff _).2 fun A B => ?_
  let ι₁ := H.toPseudofunctor.idOver (E.app A)
  let ι₂ := H.toPseudofunctor.idOver (E.app B)
  exact Pseudofunctor.OverCell.legsComm
    (isEquivalence_tensorEnd (E.isEquivalence A) (E.isEquivalence B))
    (Pseudofunctor.OverCell.sqVPaste
      (Pseudofunctor.OverCell.conjSquare
        (overCell_liftTensorSquare E (overCell_liftδSquare E A) (overCell_liftIdSquare E B))
        (overCell_liftUnitEnd E A B) (Pseudofunctor.OverCell.refl _))
      (Pseudofunctor.OverCell.sqVPaste
        (overCell_liftωSquareAt E ι₁ (ιSquareOver E) ι₂)
        (Pseudofunctor.OverCell.conjSquare
          (overCell_liftTensorSquare E (overCell_liftIdSquare E A) (overCell_liftγSquare E B))
          (Pseudofunctor.OverCell.refl _) (overCell_liftUnitEnd E A B))))
    (Pseudofunctor.OverCell.unitSquare (χSquareOver E A B))
    (overCell_middle hH _ _)
    ((E.overCell_mapComp₃ _ _ _).inv.comp <| (E.overCell_map₂ _).comp (E.overCell_mapId _))
    ((hta2_iff G).1 hG A B)

end CategoryTheory.Bicategory.MonoidalHomomorphismData

end
