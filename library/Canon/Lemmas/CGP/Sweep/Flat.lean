/-
Every closed ribbon diagram without coupons is isotopic to a sweep with the same picture.
-/
import Canon.Lemmas.CGP.Sweep.Words
import Canon.Lemmas.RibbonDiagram.Sweep.Drawn

/-!
# Closed diagrams without coupons are sweeps

A closed diagram of a ribbon graph without coupons is isotopic to the diagram of a sweep with
the same elementary events, which therefore draws the same picture: the same crossings in the
same order, with the same arcs.

The sweep is built by recursion on the diagram, for the diagram drawn on the left of any row of
parallel strands (`RibbonDiagramB.exists_sweep_realizes`).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

open LinkPicture

section Generic

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- A morphism is the morphism with the unit object added on its right, between right unitors. -/
theorem eq_rightUnitor_conj {X Y : D} (f : X ⟶ Y) :
    f = (ρ_ X).inv ≫ f ▷ 𝟙_ D ≫ (ρ_ Y).hom := by
  simp

end Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Row

/-- The flat row of the signed colours of a row followed by a list is the row followed by the
flat row of the list, up to rebracketing. -/
theorem exists_isStruct_onto (X : Row C) (l : List (C × Bool)) :
    ∃ c : flat (lettersOnto X l) ⟶ X ⊗ flat l, IsStruct c :=
  IsStruct.exists_of_letters_eq ((letters_flatRow (lettersOnto X l)).trans
    ((lettersOnto_eq X l).trans (congrArg (letters X ++ ·) (letters_flatRow l).symm)))

/-- Every row is the flat row of its signed colours, up to rebracketing. -/
theorem exists_isStruct_letters (X : Row C) : ∃ n : X ⟶ flat (letters X), IsStruct n :=
  IsStruct.exists_of_letters_eq (letters_flatRow (letters X)).symm

/-- The crossing of two rows, between morphisms with right inverses on each of the two rows and
these inverses, is the crossing of the rows that the morphisms start from. -/
theorem swap_conj (o : Bool) {X K Y M : Row C} (u : X ⟶ K) (ui : K ⟶ X) (v : Y ⟶ M)
    (vi : M ⟶ Y) (hu : u ≫ ui = 𝟙 X) (hv : v ≫ vi = 𝟙 Y) :
    (u ▷ Y ≫ K ◁ v) ≫ swap o K M ≫ (M ◁ ui ≫ vi ▷ X) = swap o X Y := by
  calc (u ▷ Y ≫ K ◁ v) ≫ swap o K M ≫ (M ◁ ui ≫ vi ▷ X)
      = u ▷ Y ≫ (K ◁ v ≫ swap o K M) ≫ M ◁ ui ≫ vi ▷ X := by simp only [Category.assoc]
    _ = (u ▷ Y ≫ swap o K Y) ≫ (v ▷ K ≫ M ◁ ui) ≫ vi ▷ X := by
      rw [swap_naturality_right]; simp only [Category.assoc]
    _ = swap o X Y ≫ (Y ◁ u ≫ Y ◁ ui) ≫ (v ▷ X ≫ vi ▷ X) := by
      rw [swap_naturality_left, ← whisker_exchange]; simp only [Category.assoc]
    _ = swap o X Y := by
      rw [← MonoidalCategory.whiskerLeft_comp, hu, ← comp_whiskerRight, hv]
      simp

/-- The full twist of a row, between a morphism with a right inverse and this inverse, is the
full twist of the row that the morphism starts from. -/
theorem tw_conj (o : Bool) {X K : Row C} (u : X ⟶ K) (ui : K ⟶ X) (hu : u ≫ ui = 𝟙 X) :
    u ≫ tw o K ≫ ui = tw o X := by
  cases o
  · have h := twist.hom.naturality u
    simp only [Functor.id_obj, Functor.id_map] at h
    show u ≫ twist.hom.app K ≫ ui = twist.hom.app X
    rw [reassoc_of% h, hu, Category.comp_id]
  · have h := twist.inv.naturality u
    simp only [Functor.id_obj, Functor.id_map] at h
    show u ≫ twist.inv.app K ≫ ui = twist.inv.app X
    rw [reassoc_of% h, hu, Category.comp_id]

end Row

/-- A diagram without coupons, drawn on the left of a row `l` of parallel strands, is realised
by a sweep with the same events. -/
theorem exists_sweep_realizes {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (hD : NoCoupon D) (l : List (C × Bool)) (p : ℕ) :
    ∃ S : Sweep C (lettersOnto X l) (lettersOnto Y l),
      S.eventsAt p = events D p ∧ S.Realizes (Row.mk D) (Row.flat l) := by
  induction D generalizing l p with
  | id X =>
    obtain ⟨c, hc⟩ := Row.exists_isStruct_onto (C := C) X l
    exact ⟨Sweep.ofEq rfl, Sweep.eventsAt_ofEq rfl p,
      Sweep.realizes_ofEq rfl (Row.IsStruct.id _) hc⟩
  | comp f g ihf ihg =>
    obtain ⟨S₁, e₁, h₁⟩ := ihf hD.1 l p
    obtain ⟨S₂, e₂, h₂⟩ := ihg hD.2 l p
    exact ⟨S₁.append S₂, (Sweep.eventsAt_append S₁ S₂ p).trans (congrArg₂ (· ++ ·) e₁ e₂),
      h₁.comp h₂⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    obtain ⟨S₁, e₁, h₁⟩ := ihf hD.1 (lettersOnto X₂ l) p
    obtain ⟨S₂, e₂, h₂⟩ := ihg hD.2 l (p + width Y₁)
    obtain ⟨c, hc⟩ := Row.exists_isStruct_onto (C := C) X₂ l
    exact ⟨S₁.append (S₂.shiftObj Y₁),
      (Sweep.eventsAt_append _ _ p).trans
        (congrArg₂ (· ++ ·) e₁ ((Sweep.eventsAt_shiftObj Y₁ S₂ p).trans e₂)),
      ((h₁.changeRow hc).comp (h₂.shiftObj Y₁)).congr
        (tensorHom_def (C := Row C) (Row.mk f) (Row.mk g)).symm⟩
  | @struct X Y s =>
    obtain ⟨c, hc⟩ := Row.exists_isStruct_onto (C := C) X l
    have h : lettersOnto X l = lettersOnto Y l := by
      rw [lettersOnto_eq, lettersOnto_eq, letters_eq_of_struct s]
    exact ⟨Sweep.ofEq h, Sweep.eventsAt_ofEq h p,
      Sweep.realizes_ofEq h (Row.IsStruct.ofStruct s) hc⟩
  | crossing X Y =>
    have h : letters X ++ (letters Y ++ l) = lettersOnto X (lettersOnto Y l) := by
      rw [lettersOnto_eq, lettersOnto_eq]
    have h' : letters Y ++ (letters X ++ l) = lettersOnto Y (lettersOnto X l) := by
      rw [lettersOnto_eq, lettersOnto_eq]
    obtain ⟨nX, hnX⟩ := Row.exists_isStruct_letters (C := C) X
    obtain ⟨nY, hnY⟩ := Row.exists_isStruct_letters (C := C) Y
    obtain ⟨nXi, hnXi, hX, -⟩ := hnX.exists_inv
    obtain ⟨nYi, hnYi, hY, -⟩ := hnY.exists_inv
    refine ⟨(Sweep.crossRows false (letters X) (letters Y) l).cast h h', ?_, ?_⟩
    · exact (Sweep.eventsAt_cast h h' _ p).trans
        ((Sweep.eventsAt_crossRows false (letters X) (letters Y) l p).trans
          (by rw [length_letters, length_letters]; rfl))
    · exact (((Sweep.realizes_crossRows false (letters X) (letters Y) l).cast h h').conj
        (u := nX ▷ (Y : Row C) ≫ Row.flat (letters X) ◁ nY)
        (v := Row.flat (letters Y) ◁ nXi ≫ nYi ▷ (X : Row C))
        (by repeat' first | assumption | constructor)
        (by repeat' first | assumption | constructor)).congr
        (Row.swap_conj false nX nXi nY nYi hX hY)
  | crossingInv X Y =>
    have h : letters Y ++ (letters X ++ l) = lettersOnto Y (lettersOnto X l) := by
      rw [lettersOnto_eq, lettersOnto_eq]
    have h' : letters X ++ (letters Y ++ l) = lettersOnto X (lettersOnto Y l) := by
      rw [lettersOnto_eq, lettersOnto_eq]
    obtain ⟨nX, hnX⟩ := Row.exists_isStruct_letters (C := C) X
    obtain ⟨nY, hnY⟩ := Row.exists_isStruct_letters (C := C) Y
    obtain ⟨nXi, hnXi, hX, -⟩ := hnX.exists_inv
    obtain ⟨nYi, hnYi, hY, -⟩ := hnY.exists_inv
    refine ⟨(Sweep.crossRows true (letters Y) (letters X) l).cast h h', ?_, ?_⟩
    · exact (Sweep.eventsAt_cast h h' _ p).trans
        ((Sweep.eventsAt_crossRows true (letters Y) (letters X) l p).trans
          (by rw [length_letters, length_letters]; rfl))
    · exact (((Sweep.realizes_crossRows true (letters Y) (letters X) l).cast h h').conj
        (u := nY ▷ (X : Row C) ≫ Row.flat (letters Y) ◁ nX)
        (v := Row.flat (letters X) ◁ nYi ≫ nXi ▷ (Y : Row C))
        (by repeat' first | assumption | constructor)
        (by repeat' first | assumption | constructor)).congr
        (Row.swap_conj true nY nYi nX nXi hY hX)
  | twist X =>
    have h : letters X ++ l = lettersOnto X l := (lettersOnto_eq X l).symm
    obtain ⟨nX, hnX⟩ := Row.exists_isStruct_letters (C := C) X
    obtain ⟨nXi, hnXi, hX, -⟩ := hnX.exists_inv
    refine ⟨(Sweep.fullTwist false (letters X) l).cast h h, ?_, ?_⟩
    · rw [Sweep.eventsAt_cast, Sweep.eventsAt_fullTwist, length_letters]
      rfl
    · exact (((Sweep.realizes_fullTwist false (letters X) l).cast h h).conj hnX hnXi).congr
        (Row.tw_conj false nX nXi hX)
  | twistInv X =>
    have h : letters X ++ l = lettersOnto X l := (lettersOnto_eq X l).symm
    obtain ⟨nX, hnX⟩ := Row.exists_isStruct_letters (C := C) X
    obtain ⟨nXi, hnXi, hX, -⟩ := hnX.exists_inv
    refine ⟨(Sweep.fullTwist true (letters X) l).cast h h, ?_, ?_⟩
    · rw [Sweep.eventsAt_cast, Sweep.eventsAt_fullTwist, length_letters]
      rfl
    · exact (((Sweep.realizes_fullTwist true (letters X) l).cast h h).conj hnX hnXi).congr
        (Row.tw_conj true nX nXi hX)
  | cup V => exact ⟨Sweep.single (SweepStep.cup V l), rfl, Sweep.realizes_cup V l⟩
  | cap V => exact ⟨Sweep.single (SweepStep.cap V l), rfl, Sweep.realizes_cap V l⟩
  | coupon X Y g => exact hD.elim

/-- A closed diagram without coupons is isotopic to the diagram of a sweep with the same
events. -/
theorem exists_sweep (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : LinkPicture.NoCoupon L) :
    ∃ S : Sweep C [] [], IsotopicB L S.diagram ∧ S.events = events L 0 := by
  obtain ⟨S, e, a, b, ha, hb, hm⟩ := exists_sweep_realizes L h [] 0
  have ha' : a = (ρ_ (𝟙_ (Row C))).inv := Row.IsStruct.eq ha (Row.IsStruct.rightUnitor_inv _)
  have hb' : b = (ρ_ (𝟙_ (Row C))).hom := Row.IsStruct.eq hb (Row.IsStruct.rightUnitor_hom _)
  subst ha' hb'
  exact ⟨S, Row.isotopic ((eq_rightUnitor_conj (Row.mk L)).trans hm.symm),
    (Sweep.eventsAt_zero S).symm.trans e⟩

/-- A closed diagram that draws a link diagram is isotopic to the diagram of a sweep that draws
the same link diagram. -/
theorem exists_sweep_linkCode
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : L.linkCode ≠ none) :
    ∃ S : Sweep C [] [], IsotopicB L S.diagram ∧ S.diagram.linkCode = L.linkCode := by
  have hL : LinkPicture.NoCoupon L :=
    (LinkPicture.linkCode_isSome_iff L).1 (Option.isSome_iff_ne_none.2 h)
  obtain ⟨S, hS, he⟩ := exists_sweep L hL
  exact ⟨S, hS, linkCode_eq_of_events_eq S.noCoupon_diagram hL (S.events_diagram.trans he)⟩

end RibbonDiagramB
