import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualData
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.WordMap
import Canon.Lemmas.StringNet.EdgeSlide
import Canon.StringNet.ExtendedClosedSpace

/-!
# The vertices of string nets in normal form as colours of drawn vertices

In normal form the vertex in a face with a boundary value `y` is a morphism from the object under
`y` to the word of the face.  The edge from the marked point, bent round, makes it a morphism from
the unit, the colour of a vertex of a drawn graph whose first half-edge is this edge.

## Main definitions and results

* `BordismPresentation.StringNets.bendDisc`: the edge from the marked point bent round.
* `BordismPresentation.StringNets.bendDiscEquiv`: every colour comes from exactly one vertex.
* `BordismPresentation.StringNets.discTarget_boundaryWord`: it is the colour of a drawn vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource pivotalCoevaluation pivotalEvaluation contractLeg walk
  boundaryWord)

universe w v u t

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The word `W` with the dual of the object under the boundary value, if there is one, in front. -/
def discTarget : Option (Center C) → C → C
  | none, W => W
  | some y, W => (y.1ᘁ : C) ⊗ W

/-- A morphism of words with the dual of the boundary value in front. -/
def discTargetMap : ∀ (y : Option (Center C)) {W W' : C}, (W ⟶ W') →
    (discTarget y W ⟶ discTarget y W')
  | none, _, _, m => m
  | some y, _, _, m => (y.1ᘁ : C) ◁ m

variable [PivotalCategoryB C]

/-- The vertex of a face with the edge from the marked point, if there is one, bent round. -/
def bendDisc : ∀ (y : Option (Center C)) {W : C}, (discSource y ⟶ W) → (𝟙_ C ⟶ discTarget y W)
  | none, _, φ => φ
  | some y, _, φ => pivotalCoevaluation y.1 ≫ (y.1ᘁ : C) ◁ φ

/-- Bending is natural in the word. -/
theorem bendDisc_comp : ∀ (y : Option (Center C)) {W W' : C} (φ : discSource y ⟶ W) (m : W ⟶ W'),
    bendDisc y (φ ≫ m) = bendDisc y φ ≫ discTargetMap y m
  | none, _, _, _, _ => rfl
  | some y, _, _, φ, m => (congrArg (pivotalCoevaluation y.1 ≫ ·)
      (whiskerLeft_comp (y.1ᘁ : C) (X := y.1) φ m)).trans (Category.assoc _ _ _).symm

/-- Every morphism from the unit is a vertex bent in exactly one way. -/
theorem bendDisc_bijective : ∀ (y : Option (Center C)) (W : C),
    Function.Bijective (bendDisc y (W := W))
  | none, _ => Function.bijective_id
  | some y, W => by
    have h : Function.LeftInverse (contractLeg (W := W) (pivotalEvaluation y.1))
        (bendDisc (some y)) := fun φ =>
      (_root_.StringNet.contractLeg_comp_whiskerLeft (pivotalEvaluation y.1)
        (pivotalCoevaluation y.1) φ).trans ((congrArg (· ≫ φ)
        (_root_.StringNet.contractLeg_pivotalEvaluation_pivotalCoevaluation y.1)).trans
          (Category.id_comp φ))
    exact ⟨h.injective, fun ψ => ⟨_, _root_.StringNet.contractLeg_signedPairing_injective false y.1
      (h (contractLeg (pivotalEvaluation y.1) ψ))⟩⟩

variable [Preadditive C] [MonoidalPreadditive C]

/-- Bending is additive. -/
theorem bendDisc_add : ∀ (y : Option (Center C)) {W : C} (φ φ' : discSource y ⟶ W),
    bendDisc y (φ + φ') = bendDisc y φ + bendDisc y φ'
  | none, _, _, _ => rfl
  | some y, _, φ, φ' => (congrArg (pivotalCoevaluation y.1 ≫ ·)
      (MonoidalPreadditive.whiskerLeft_add (X := (y.1ᘁ : C)) (Y := y.1) φ φ')).trans
        (Preadditive.comp_add _ _ _ _ _ _)

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Bending is homogeneous. -/
theorem bendDisc_smul (c : k) : ∀ (y : Option (Center C)) {W : C} (φ : discSource y ⟶ W),
    bendDisc y (c • φ) = c • bendDisc y φ
  | none, _, _ => rfl
  | some y, _, φ => (congrArg (pivotalCoevaluation y.1 ≫ ·)
      (MonoidalLinear.whiskerLeft_smul (y.1ᘁ : C) (Y := y.1) c φ)).trans
        (Linear.comp_smul _ _ _ _ _ _)

variable (k) in
/-- **Vertices of string nets and colours of drawn vertices.** -/
noncomputable def bendDiscEquiv (y : Option (Center C)) (W : C) :
    (discSource y ⟶ W) ≃ₗ[k] (𝟙_ C ⟶ discTarget y W) :=
  LinearEquiv.ofBijective
    { toFun := bendDisc y
      map_add' := bendDisc_add y
      map_smul' := fun c => bendDisc_smul c y }
    (bendDisc_bijective y W)

end Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {o : _root_.StringNet.Orientation M}
  {Y : F → Option (Center C)}

variable (Y) in
/-- The colours of the edges from the marked points. -/
def discColour (f : {f | (Y f).isSome}) : C :=
  ((Y f).get f.2).1

/-- The half-edges at the centre of a face. -/
theorem markedHalfEdges_inl (f : F) :
    Y f = none ∧ markedHalfEdges base o {f | (Y f).isSome} (.inl f) =
        (walk M (base.1 f)).map (fun d => (.inl (M.edge d), o.1 d)) ∨
      ∃ (y : Center C) (g : {f | (Y f).isSome}), Y f = some y ∧ discColour Y g = y.1 ∧
        markedHalfEdges base o {f | (Y f).isSome} (.inl f) =
          (.inr g, false) :: (walk M (base.1 f)).map fun d => (.inl (M.edge d), o.1 d) := by
  rcases hy : Y f with _ | y
  · exact .inl ⟨rfl, by simp [markedHalfEdges, hy]⟩
  · exact .inr ⟨y, ⟨f, by simp [hy]⟩, rfl, by simp [discColour, hy], by simp [markedHalfEdges, hy]⟩

variable [RightRigidCategory C]

/-- The word of a face with the boundary value in front is the product over the half-edges at the
centre. -/
theorem discTarget_listObj {oS : D → C} (oS' : (E ⊕ {f | (Y f).isSome}) × Bool → C)
    (h : ∀ d, oS d = oS' (.inl (M.edge d), o.1 d))
    (h' : ∀ g, oS' (.inr g, false) = ((discColour Y g)ᘁ : C)) (f : F) :
    discTarget (Y f) (listObj oS (walk M (base.1 f))) =
      listObj oS' (markedHalfEdges base o {f | (Y f).isSome} (.inl f)) := by
  have hS := fun l : List D => listObj_map_eq (o := oS') (l := l) fun d _ => h d
  rcases markedHalfEdges_inl (base := base) (o := o) (Y := Y) f with ⟨hy, hl⟩ | ⟨y, g, hy, hg, hl⟩
  · rw [hl, hy]
    exact hS _
  · rw [hl, hy]
    exact congrArg₂ (· ⊗ ·) ((h' g).trans (by rw [hg])).symm (hS _)

/-- A tensor product of morphisms over the half-edges at the centre of a face, trivial on the edge
from the marked point. -/
theorem discTargetMap_heq {oS oT : D → C} {μ : ∀ d, oS d ⟶ oT d}
    {oS' oT' : (E ⊕ {f | (Y f).isSome}) × Bool → C} {μ' : ∀ a, oS' a ⟶ oT' a}
    (h : ∀ d, oS d = oS' (.inl (M.edge d), o.1 d) ∧ oT d = oT' (.inl (M.edge d), o.1 d) ∧
      HEq (μ d) (μ' (.inl (M.edge d), o.1 d)))
    (h' : ∀ g, oS' (.inr g, false) = ((discColour Y g)ᘁ : C) ∧
      oT' (.inr g, false) = ((discColour Y g)ᘁ : C) ∧
      HEq (μ' (.inr g, false)) (𝟙 ((discColour Y g)ᘁ : C))) (f : F) :
    HEq (discTargetMap (Y f) (listMap μ (walk M (base.1 f))))
      (listMap μ' (markedHalfEdges base o {f | (Y f).isSome} (.inl f))) := by
  have hm := fun l : List D => listMap_map_heq (μ' := μ') (l := l) fun d _ => h d
  rcases markedHalfEdges_inl (base := base) (o := o) (Y := Y) f with ⟨hy, hl⟩ | ⟨y, g, hy, hg, hl⟩
  · rw [hl, hy]
    exact hm _
  · obtain ⟨h1, h2, h3⟩ := h' g
    rw [hg] at h1 h2 h3
    rw [hl, hy]
    exact (heq_of_eq (id_tensorHom _ _).symm).trans (tensorHom_heq h1.symm h2.symm
      (listObj_map_eq fun d _ => (h d).1) (listObj_map_eq fun d _ => (h d).2.1) h3.symm (hm _))

variable (o Y) in
/-- The word of a face with the boundary value in front is that of its drawn vertex. -/
theorem discTarget_boundaryWord (X : E → C) (f : F) :
    discTarget (Y f) (boundaryWord M o base.1 X f) =
      lineObj (faceEnds base o (discColour Y) X f) :=
  (discTarget_listObj (fun a => lineLetter (Sum.elim X (discColour Y) a.1, a.2)) (fun _ => rfl)
    (fun _ => rfl) f).trans ((listObj_map_eq (o := lineLetter)
      (s := fun a : (E ⊕ {f | (Y f).isSome}) × Bool => (Sum.elim X (discColour Y) a.1, a.2))
      fun _ _ => rfl).trans
        (congrArg lineObj (map_markedHalfEdges o X (discColour Y) f)))

variable [PivotalCategoryB C]

/-- The colours of the drawn vertices of a normal form. -/
noncomputable def centreColour {X : E → C}
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) (f : F) :
    𝟙_ C ⟶ lineObj (faceEnds base o (discColour Y) X f) :=
  bendDisc (Y f) (ψ f) ≫ eqToHom (discTarget_boundaryWord o Y X f)

/-- **Every colour comes from a normal form.** -/
theorem centreColour_surjective (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o (discColour Y) X f)) :
    ∃ φ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f, centreColour φ = ψ := by
  choose φ hφ using fun f => (bendDisc_bijective (Y f) _).2
    (ψ f ≫ eqToHom (discTarget_boundaryWord o Y X f).symm)
  exact ⟨φ, funext fun f => by simp [centreColour, hφ]⟩

end BordismPresentation.StringNets
