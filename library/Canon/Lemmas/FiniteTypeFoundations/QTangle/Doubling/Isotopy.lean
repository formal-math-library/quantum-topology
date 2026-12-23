/-
Doubled strands of isotopic framed tangles.
-/
import Canon.Lemmas.Checks.PivotalCategory
import Canon.Lemmas.DouglasReutter.Strictification.Pairings
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Induction
import Canon.Lemmas.FurtherNotions.KirbyValue.LinearRibbon
import Canon.Lemmas.Tangle.Coloured.ValueRules
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Doubled strands and isotopy

Framed tangles form a ribbon category, so a framed tangle whose strands are coloured by objects of
this category has a value there. If the colour of the marked strands is two strands and that of the
others is one strand, the value is the framed tangle with the marked strands doubled. As the value
depends on the isotopy class only, doubles of isotopic framed tangles are isotopic.

## Main definitions

* `FiniteTypeFoundations.MarkedColour.colour`: the colour of a strand.

## Main results

* `FiniteTypeFoundations.MarkedColour.exists_hasValue`: the value of a word of slabs.
* `FiniteTypeFoundations.wordClass_flatMap_doubleSlab_eq`: if two words with marked strands have the
  same class, so have the words with the marked strands doubled.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open TangleB.FramedHom (HasValue hasValue_strands stacking)

noncomputable section

universe w v u

namespace FurtherNotions.LinearRibbon

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- On linear combinations the twisted pairing is the given one. -/
theorem twistedPairing_twist (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    (TensorCat.twistedPairing (twist k θ) (Free.of k X)).coevaluation' =
        of k (TensorCat.twistedPairing θ X).coevaluation' ∧
      (TensorCat.twistedPairing (twist k θ) (Free.of k X)).evaluation' =
        of k (TensorCat.twistedPairing θ X).evaluation' := by
  constructor
  · refine Eq.trans (b := (of k (η_ X Xᘁ) ≫ of k (β_ Xᘁ X).inv) ≫
      extend (fun h => Xᘁ ◁ h) (of k (θ.inv.app X))) rfl ?_
    rw [extend_of, ← of_comp, ← of_comp]
    rfl
  · refine Eq.trans (b := extend (fun h => h ▷ Xᘁ) (of k (θ.hom.app X)) ≫
      of k (β_ X Xᘁ).hom ≫ of k (ε_ X Xᘁ)) rfl ?_
    rw [extend_of, ← of_comp, ← of_comp]
    rfl

end FurtherNotions.LinearRibbon

namespace FiniteTypeFoundations

namespace MarkedColour

open FurtherNotions (LinearRibbon.of LinearRibbon.of_id LinearRibbon.twistedPairing_twist)

/-! ### Two parallel strands in the ribbon category of framed tangles -/

/-- The twisted pairing of a strand is made of the minimum and the maximum of the other
direction. -/
theorem twistedPairing_pt : (TensorCat.twistedPairing RibbonCat.twist (pt true) :
    ExactPairing (pt false) (pt true)) = pairing' true := by
  refine Checks.PivotalCategory.exactPairing_ext (Eq.trans ?_ (cap'_eq true).symm)
  exact congrArg (fun f => f ▷ pt false ≫ (β_ (pt true) (pt false)).hom ≫ RibbonCat.cap true)
    (twistApp_pt true)

/-- The twisted pairing of two strands is made of nested minima and maxima. -/
theorem twistedPairing_pair : (TensorCat.twistedPairing RibbonCat.twist (ofList [true, true]) :
    ExactPairing (ofList [false, false]) (ofList [true, true])) =
      @ExactPairing.tensor _ _ _ (pt false) (pt false) (pt true) (pt true) (pairing' true)
        (pairing' true) := by
  rw [← twistedPairing_pt]
  exact (Pivotal.twistedSwap_tensor RibbonCat.isTwist_twist (X := pt true) (X' := (pt true)ᘁ)
    (Y := pt true) (Y' := (pt true)ᘁ) inferInstance inferInstance).symm

/-- The braiding of the copies of two strands. -/
theorem braiding_copies (s t : Bool × Bool) :
    (∃ h, (β_ (ofList (copies s)) (ofList (copies t))).hom = ofWord (doubleBox true s t) h) ∧
      ∃ h, (β_ (ofList (copies t)) (ofList (copies s))).inv = ofWord (doubleBox false s t) h := by
  rcases s with ⟨s, _ | _⟩ <;> rcases t with ⟨t, _ | _⟩
  · exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, congrArg Iso.inv (braiding_pt_pt t s)⟩
  · refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩,
      (BraidedCategory.braiding_tensor_left_inv (pt t) (pt t) (pt s)).trans ?_⟩
    rw [braiding_pt_pt]
    rfl
  · refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩,
      (BraidedCategory.braiding_tensor_right_inv (pt t) (pt s) (pt s)).trans ?_⟩
    rw [braiding_pt_pt]
    rfl
  · refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
        (BraidedCategory.braiding_tensor_right_hom (pt s ⊗ pt s) (pt t) (pt t)).trans ?_⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩,
        (BraidedCategory.braiding_tensor_left_inv (pt t) (pt t) (pt s ⊗ pt s)).trans ?_⟩
    · rw [BraidedCategory.braiding_tensor_left_hom, braiding_pt_pt]
      rfl
    · rw [BraidedCategory.braiding_tensor_right_inv, braiding_pt_pt]
      rfl

/-! ### Words of slabs as linear combinations -/

attribute [local instance] FurtherNotions.LinearRibbon.monoidalCategory
  FurtherNotions.LinearRibbon.monoidalPreadditive FurtherNotions.LinearRibbon.braidedCategory
  FurtherNotions.LinearRibbon.rightRigidCategory

/-- A word of signs as an object of the category of linear combinations of framed tangles. -/
def obj (v : List Bool) : Free ℤ RibbonCat := Free.of ℤ (ofList v)

/-- The morphism of a word of slabs as a linear combination. -/
def mor {v w : List Bool} (W : List (Slab sig)) (h : IsPath v W w) : obj v ⟶ obj w :=
  LinearRibbon.of ℤ (ofWord W h)

/-- The morphism `φ` is that of the word of slabs `W`, which leads from `v` to `w`. -/
structure IsOfWord {X Y : Free ℤ RibbonCat} (φ : X ⟶ Y) (v w : List Bool) (W : List (Slab sig)) :
    Prop where
  /-- The source is the word `v`. -/
  source : X = obj v
  /-- The target is the word `w`. -/
  target : Y = obj w
  /-- The morphism is that of `W`. -/
  heq : ∃ h : IsPath v W w, HEq φ (mor W h)

variable {X Y Z : Free ℤ RibbonCat} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {u v w : List Bool}
  {W W' : List (Slab sig)}

/-- The identity is the morphism of the empty word. -/
theorem isOfWord_id (h : X = obj v) : IsOfWord (𝟙 X) v v [] := by
  subst X
  exact ⟨rfl, rfl, rfl, heq_of_eq (LinearRibbon.of_id (ofList v)).symm⟩

/-- The morphism of a word is that of the word. -/
theorem isOfWord_of_eq {φ : obj v ⟶ obj w} (h : IsPath v W w) (e : φ = mor W h) :
    IsOfWord φ v w W :=
  ⟨rfl, rfl, h, heq_of_eq e⟩

/-- The right unitors are the morphisms of the empty word. -/
theorem isOfWord_rightUnitor (h : X = obj v) :
    IsOfWord (ρ_ X).hom (v ++ []) v [] ∧ IsOfWord (ρ_ X).inv v (v ++ []) [] := by
  subst X
  exact ⟨⟨rfl, rfl, List.append_nil v, HEq.rfl⟩, rfl, rfl, (List.append_nil v).symm, HEq.rfl⟩

/-- The braiding of the copies of two strands is the word of their crossings. -/
theorem isOfWord_braiding (s t : Bool × Bool) (hX : X = obj (copies s))
    (hY : Y = obj (copies t)) :
    IsOfWord (β_ X Y).hom (copies s ++ copies t) (copies t ++ copies s) (doubleBox true s t) ∧
      IsOfWord (β_ Y X).inv (copies s ++ copies t) (copies t ++ copies s)
        (doubleBox false s t) := by
  obtain ⟨⟨h, e⟩, h', e'⟩ := braiding_copies s t
  subst X Y
  exact ⟨isOfWord_of_eq h (congrArg (LinearRibbon.of ℤ) e),
    isOfWord_of_eq h' (congrArg (LinearRibbon.of ℤ) e')⟩

namespace IsOfWord

/-- A composite is the morphism of the composite word. -/
theorem comp (h : IsOfWord φ u v W) (h' : IsOfWord ψ v w W') : IsOfWord (φ ≫ ψ) u w (W ++ W') := by
  obtain ⟨rfl, rfl, hp, e⟩ := h
  obtain ⟨-, rfl, hp', e'⟩ := h'
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq e'
  exact ⟨rfl, rfl, hp.append hp', heq_of_eq (FurtherNotions.LinearRibbon.of_comp _ _).symm⟩

/-- A composite with a morphism of the empty word. -/
theorem comp_nil (h : IsOfWord φ u v W) (h' : IsOfWord ψ v w []) : IsOfWord (φ ≫ ψ) u w W :=
  List.append_nil W ▸ h.comp h'

/-- Strands on the left. -/
theorem whiskerLeft (h : IsOfWord φ v w W) (hZ : Z = obj u) :
    IsOfWord (Z ◁ φ) (u ++ v) (u ++ w) (W.map (Slab.addLeft u)) := by
  obtain ⟨rfl, rfl, hp, e⟩ := h
  obtain rfl := eq_of_heq e
  subst Z
  exact ⟨rfl, rfl, hp.addLeft u, heq_of_eq ((FurtherNotions.LinearRibbon.whiskerLeft_of _ _).trans
    (congrArg _ (ofWord_map_addLeft u hp (hp.addLeft u)).symm))⟩

/-- Strands on the right. -/
theorem whiskerRight (h : IsOfWord φ v w W) (hZ : Z = obj u) :
    IsOfWord (φ ▷ Z) (v ++ u) (w ++ u) (W.map (Slab.addRight u)) := by
  obtain ⟨rfl, rfl, hp, e⟩ := h
  obtain rfl := eq_of_heq e
  subst Z
  exact ⟨rfl, rfl, hp.addRight u, heq_of_eq ((FurtherNotions.LinearRibbon.of_whiskerRight _ _).trans
    (congrArg _ (ofWord_map_addRight u hp (hp.addRight u)).symm))⟩

/-- Equalities of the objects do not matter. -/
theorem eqToHom {X' Y' : Free ℤ RibbonCat} (h : IsOfWord φ v w W) (hX : X' = X) (hY : Y = Y') :
    IsOfWord (eqToHom hX ≫ φ ≫ eqToHom hY) v w W := by
  subst hX hY
  simpa using h

end IsOfWord

/-- The comparison of the strands of a concatenation with those of its two parts is an equality of
objects. -/
theorem exists_appIso_eq (a b : List (Free ℤ RibbonCat × Bool)) :
    ∃ h, appIso signedObj a b = eqToIso h := by
  have key : ∃ h, (appIso signedObj a b).hom = eqToHom h := by
    induction a with
    | nil => exact ⟨rfl, LinearRibbon.of_id _⟩
    | cons s a ih =>
      obtain ⟨h, e⟩ := ih
      have hα (X Y Z : Free ℤ RibbonCat) : ∃ h, (α_ X Y Z).inv = eqToHom h := by
        have key {v w : List Bool} (h : IsPath (S := sig) v [] w) :
            LinearRibbon.of ℤ (ofWord [] h) = eqToHom (congrArg obj h) := by
          cases h
          exact LinearRibbon.of_id _
        exact ⟨_, key (List.append_assoc X Y Z).symm⟩
      obtain ⟨h', e'⟩ := hα (signedObj s) (listObj signedObj a) (listObj signedObj b)
      exact ⟨(congrArg (_ ⊗ ·) h).trans h',
        (appIso_cons_hom ..).trans (by rw [e, e', whiskerLeft_eqToHom, eqToHom_trans])⟩
  obtain ⟨h, e⟩ := key
  exact ⟨h, Iso.ext e⟩

/-! ### The value of a word with marked strands -/

/-- The colour of a strand: two strands for a marked one. -/
def colour (s : Bool × Bool) : Free ℤ RibbonCat × Bool := (obj (copies (true, s.2)), s.1)

/-- The object of the colour of a strand with its direction. -/
theorem signedObj_colour (s : Bool × Bool) : signedObj (colour s) = obj (copies s) := by
  rcases s with ⟨_ | _, _ | _⟩ <;> rfl

/-- The object of the colours of some strands with their directions. -/
theorem listObj_colour (V : List (Bool × Bool)) :
    listObj signedObj (V.map colour) = obj (V.flatMap copies) := by
  induction V with
  | nil => rfl
  | cons s V ih =>
    rw [List.map_cons, listObj, ih, signedObj_colour]
    rfl

/-- The directions of coloured strands. -/
theorem map_snd_colour (V : List (Bool × Bool)) : (V.map colour).map Prod.snd = V.map Prod.fst :=
  List.map_map

/-- The twist of linear combinations of framed tangles. -/
abbrev linearTwist : 𝟭 (Free ℤ RibbonCat) ≅ 𝟭 (Free ℤ RibbonCat) :=
  FurtherNotions.LinearRibbon.twist ℤ RibbonCat.twist

/-- The value of a generator. -/
theorem exists_hasValue_gen (g : Gen markedSig) :
    ∃ φ, HasValue linearTwist (genClass (plainGen g)) (g.dom.map colour) (g.cod.map colour) φ ∧
      IsOfWord φ (g.dom.flatMap copies) (g.cod.flatMap copies) (doubleGen g) := by
  rcases g with ⟨p, s, t⟩ | ⟨s, x⟩ | ⟨s, x⟩
  · have h (p : Bool) {φ : signedObj (colour s) ⊗ signedObj (colour t) ⟶
        signedObj (colour t) ⊗ signedObj (colour s)}
        (hφ : IsOfWord φ (copies s ++ copies t) (copies t ++ copies s) (doubleBox p s t)) :
        IsOfWord (signedObj (colour s) ◁ (ρ_ (signedObj (colour t))).hom ≫ φ ≫
          signedObj (colour t) ◁ (ρ_ (signedObj (colour s))).inv) (copies s ++ (copies t ++ []))
            (copies t ++ (copies s ++ [])) (doubleBox p s t) :=
      ((isOfWord_rightUnitor (signedObj_colour t)).1.whiskerLeft (signedObj_colour s)).comp
        (hφ.comp_nil
          ((isOfWord_rightUnitor (signedObj_colour s)).2.whiskerLeft (signedObj_colour t)))
    obtain ⟨h₁, h₂⟩ := isOfWord_braiding s t (signedObj_colour s) (signedObj_colour t)
    cases p
    · exact ⟨_, fun P hP => hP.2.2.1 s.1 t.1 (colour s).1 (colour t).1, h _ h₂⟩
    · exact ⟨_, fun P hP => hP.2.1 s.1 t.1 (colour s).1 (colour t).1, h _ h₁⟩
  · have h (s : Bool) := (isOfWord_rightUnitor (signedObj_colour (!s, x))).2.whiskerLeft
      (signedObj_colour (s, x))
    cases s
    · refine ⟨_, fun P hP => hP.2.2.2.2.1 (colour (true, x)).1, .comp_nil ?_ (h false)⟩
      cases x
      · exact isOfWord_of_eq ⟨rfl, rfl⟩ ((LinearRibbon.twistedPairing_twist _ _).1.trans
          (congrArg (fun p : ExactPairing (pt false) (pt true) =>
            LinearRibbon.of ℤ p.coevaluation') twistedPairing_pt))
      · exact isOfWord_of_eq ⟨rfl, rfl, rfl⟩ ((LinearRibbon.twistedPairing_twist _ _).1.trans
          (congrArg (fun p : ExactPairing (ofList [false, false]) (ofList [true, true]) =>
            LinearRibbon.of ℤ p.coevaluation') twistedPairing_pair))
    · refine ⟨_, fun P hP => hP.2.2.2.1 (colour (true, x)).1, .comp_nil ?_ (h true)⟩
      cases x
      · exact isOfWord_of_eq ⟨rfl, rfl⟩ rfl
      · exact isOfWord_of_eq ⟨rfl, rfl, rfl⟩ rfl
  · have h (s : Bool) := (isOfWord_rightUnitor (signedObj_colour (s, x))).1.whiskerLeft
      (signedObj_colour (!s, x))
    cases s
    · refine ⟨_, fun P hP => hP.2.2.2.2.2.2.1 (colour (true, x)).1, (h false).comp ?_⟩
      cases x
      · exact isOfWord_of_eq ⟨rfl, rfl⟩ ((LinearRibbon.twistedPairing_twist _ _).2.trans
          (congrArg (fun p : ExactPairing (pt false) (pt true) =>
            LinearRibbon.of ℤ p.evaluation') twistedPairing_pt))
      · exact isOfWord_of_eq ⟨rfl, rfl, rfl⟩ ((LinearRibbon.twistedPairing_twist _ _).2.trans
          (congrArg (fun p : ExactPairing (ofList [false, false]) (ofList [true, true]) =>
            LinearRibbon.of ℤ p.evaluation') twistedPairing_pair))
    · refine ⟨_, fun P hP => hP.2.2.2.2.2.1 (colour (true, x)).1, (h true).comp ?_⟩
      cases x
      · exact isOfWord_of_eq ⟨rfl, rfl⟩ rfl
      · exact isOfWord_of_eq ⟨rfl, rfl, rfl⟩ rfl

/-- The value of a slab. -/
theorem exists_hasValue_slab (s : Slab markedSig) :
    ∃ φ, HasValue linearTwist (stacking.slabClass (plainSlab s)) (s.src.map colour)
      (s.tgt.map colour) φ ∧
        IsOfWord φ (s.src.flatMap copies) (s.tgt.flatMap copies) (doubleSlab s) := by
  obtain ⟨φ, h, hφ⟩ := exists_hasValue_gen s.gen
  rw [Slab.src, Slab.tgt, List.map_append, List.map_append, List.map_append, List.map_append]
  refine ⟨_, (hasValue_strands _ (s.left.map colour) (map_snd_colour _)).tensor
    (h.tensor (hasValue_strands _ (s.right.map colour) (map_snd_colour _))), ?_⟩
  choose e he using exists_appIso_eq
  simp only [he, eqToIso.hom, eqToIso.inv, id_tensorHom, tensorHom_id, List.flatMap_append,
    doubleSlab, ← List.map_map]
  exact (((hφ.whiskerRight (listObj_colour s.right)).eqToHom _ _).whiskerLeft
    (listObj_colour s.left)).eqToHom _ _

/-- **The value of a word of slabs**, if a marked strand has the colour of two strands, is the word
with the marked strands doubled. -/
theorem exists_hasValue {W : List (Slab markedSig)} {V V' : List (Bool × Bool)} (h : IsPath V W V')
    {v w : List Bool} (hp : IsPath v (W.map plainSlab) w) (hv : v = V.map Prod.fst) :
    ∃ φ, HasValue linearTwist (stacking.wordClass _ hp) (V.map colour) (V'.map colour) φ ∧
      IsOfWord φ (V.flatMap copies) (V'.flatMap copies) (W.flatMap doubleSlab) := by
  induction W generalizing V v with
  | nil =>
    obtain rfl : V = V' := h
    obtain rfl : v = w := hp
    exact ⟨_, hasValue_strands _ (V.map colour) ((map_snd_colour V).trans hv.symm),
      isOfWord_id (listObj_colour V)⟩
  | cons s W ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨φ, h₁, hφ⟩ := exists_hasValue_slab s
    obtain ⟨ψ, h₂, hψ⟩ := ih h hp (by
      obtain ⟨L, g, R⟩ := s
      rcases g with g | x | x <;> simp [Slab.tgt, plainSlab, plainGen, Gen.cod])
    exact ⟨_, h₁.comp h₂, hφ.comp hψ⟩

/-- The word with the marked strands doubled depends on the class only. -/
theorem ofWord_flatMap_doubleSlab_eq {W W' : List (Slab markedSig)} {V V' : List (Bool × Bool)}
    (h : IsPath V W V') (h' : IsPath V W' V')
    (e : stacking.wordClass _ (isPath_plainSlab h) = stacking.wordClass _ (isPath_plainSlab h'))
    (hc : (stacking.wordClass _ (isPath_plainSlab h)).NoCircles) :
    ofWord _ (isPath_doubleSlab h) = ofWord _ (isPath_doubleSlab h') := by
  obtain ⟨φ, h₁, -, -, _, e₁⟩ := exists_hasValue h (isPath_plainSlab h) rfl
  obtain ⟨ψ, h₂, -, -, _, e₂⟩ := exists_hasValue h' (isPath_plainSlab h') rfl
  have hθ := FurtherNotions.LinearRibbon.isRibbon_twist (k := ℤ) RibbonCat.isRibbon_twist
  obtain rfl : φ = ψ := (h₁.eq_cval hθ hc).trans
    ((congrArg (fun f => FramedHom.cval hθ f _ _) e).trans (h₂.eq_cval hθ (e ▸ hc)).symm)
  exact FurtherNotions.LinearRibbon.of_injective (k := ℤ) (eq_of_heq (e₁.symm.trans e₂))

end MarkedColour

/-- **Doubles of isotopic framed tangles are isotopic.** If two words with marked strands have the
same class, and no circles, the words with the marked strands doubled have the same class. -/
theorem wordClass_flatMap_doubleSlab_eq {W W' : List (Slab markedSig)} {V V' : List (Bool × Bool)}
    (h : IsPath V W V') (h' : IsPath V W' V')
    (e : stacking.wordClass _ (isPath_plainSlab h) = stacking.wordClass _ (isPath_plainSlab h'))
    (hc : (stacking.wordClass _ (isPath_plainSlab h)).NoCircles) :
    stacking.wordClass _ (isPath_doubleSlab h) = stacking.wordClass _ (isPath_doubleSlab h') := by
  rw [← stacking.real_ofWord, ← stacking.real_ofWord,
    MarkedColour.ofWord_flatMap_doubleSlab_eq h h' e hc]

end FiniteTypeFoundations

end
