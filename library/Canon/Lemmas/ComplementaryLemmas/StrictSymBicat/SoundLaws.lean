/-
Sound operations satisfy the laws of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Sound

/-!
# The laws of sound operations

Operations that satisfy every equation that holds in all symmetric monoidal bicategories give a
symmetric monoidal bicategory: each law is the value of the law of the free one.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.SymOps.IsSound

open CellTypes

variable {D : SymOps} (h : D.IsSound)

/-- The formal composites with their 1-cells and the classes of 2-cells. -/
abbrev Formal (D : SymOps) : Type := Carrier D.cellTypes.freeOps_laws₁

/-- An object as a formal composite. -/
abbrev l₀ (a : D.Obj) : Formal D := Word.of a

/-- A 1-cell as a formal composite. -/
abbrev l₁ {a b : D.Obj} (f : D.Hom a b) : l₀ a ⟶ l₀ b := Path₁.of f

/-- A 2-cell as a class of formal composites. -/
abbrev l₂ {a b : D.Obj} {f g : D.Hom a b} (η : D.Hom₂ f g) : l₁ f ⟶ l₁ g := letter η

/-- A pair of objects as formal composites. -/
abbrev pair₀ (a : D.Obj × D.Obj) : Formal D × Formal D := (l₀ a.1, l₀ a.2)

/-- A pair of 1-cells as formal composites. -/
abbrev pair₁ {h₁ : D.Laws₁} {a b : Carrier h₁ × Carrier h₁} (f : a ⟶ b) : pair₀ a ⟶ pair₀ b :=
  l₁ f.1 ×ₘ l₁ f.2

/-- A pair of 2-cells as classes of formal composites. -/
abbrev pair₂ {h₁ : D.Laws₁} {a b : Carrier h₁ × Carrier h₁} {f g : a ⟶ b} (η : f ⟶ g) :
    pair₁ f ⟶ pair₁ g :=
  l₂ η.1 ×ₘ l₂ η.2

/-- A triple of objects as formal composites. -/
abbrev triple₀ (a : (D.Obj × D.Obj) × D.Obj) : (Formal D × Formal D) × Formal D :=
  ((l₀ a.1.1, l₀ a.1.2), l₀ a.2)

/-- A triple of 1-cells as formal composites. -/
abbrev triple₁ {h₁ : D.Laws₁} {a b : (Carrier h₁ × Carrier h₁) × Carrier h₁} (f : a ⟶ b) :
    triple₀ a ⟶ triple₀ b :=
  (l₁ f.1.1 ×ₘ l₁ f.1.2) ×ₘ l₁ f.2

/-- A triple of 2-cells as classes of formal composites. -/
abbrev triple₂ {h₁ : D.Laws₁} {a b : (Carrier h₁ × Carrier h₁) × Carrier h₁} {f g : a ⟶ b}
    (η : f ⟶ g) : triple₁ f ⟶ triple₁ g :=
  (l₂ η.1.1 ×ₘ l₂ η.1.2) ×ₘ l₂ η.2

/-- Sound operations satisfy the second layer of laws. -/
theorem laws₂ : Laws₂ h.laws₁ := by
  have k := D.cellTypes.freeOps_laws₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ f
    have e := congrArg h.value (k.1 (pair₁ f))
    exact e
  · intro _ _ _ _ _ η θ
    have e := congrArg h.value (k.2.1 (pair₂ η) (pair₂ θ))
    exact e
  · intro _ _ _ f _ _ η
    have e := congrArg h.value (k.2.2.1 (pair₁ f) (pair₂ η))
    exact e
  · intro _ _ _ _ _ η g
    have e := congrArg h.value (k.2.2.2.1 (pair₂ η) (pair₁ g))
    exact e
  · intro _ _ _ _ f g i
    have e := congrArg h.value (k.2.2.2.2.1 (pair₁ f) (pair₁ g) (pair₁ i))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.2.2.1 (pair₁ f))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.2.2.2 (pair₁ f))
    exact e

set_option maxHeartbeats 2000000 in
/-- The associators of sound operations are an adjoint equivalence. -/
theorem laws₃_assoc :
    AdjointEquivalenceLaws (F := tensorLeftAssoc (tensor h.laws₂))
      (G := tensorRightAssoc (tensor h.laws₂)) (fun X => D.assoc X.1.1 X.1.2 X.2)
      (fun _ _ f => cellIso h.laws₁ (.assocNat f.1.1 f.1.2 f.2))
      (fun X => D.assocInv X.1.1 X.1.2 X.2)
      (fun _ _ f => cellIso h.laws₁ (.assocInvNat f.1.1 f.1.2 f.2))
      (fun X => cellIso h.laws₁ (.assocUnit X.1.1 X.1.2 X.2))
      (fun X => cellIso h.laws₁ (.assocCounit X.1.1 X.1.2 X.2)) := by
  have k := D.cellTypes.freeOps_laws₃_assoc
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ η
    have e := congrArg h.value (k.1.1 (triple₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.1.2.1 (triple₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.1.2.2 (triple₁ f) (triple₁ g))
    exact e
  · intro _ _ _ _ η
    have e := congrArg h.value (k.2.1.1 (triple₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.2.1.2.1 (triple₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.2.1.2.2 (triple₁ f) (triple₁ g))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.1 (triple₁ f))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.1 (triple₁ f))
    exact e
  · intro a
    refine Iso.ext ?_
    have e := congrArg h.value (congrArg Iso.hom (k.2.2.2.2 (triple₀ a)))
    exact e

set_option maxHeartbeats 2000000 in
/-- The left unitors of sound operations are an adjoint equivalence. -/
theorem laws₃_left :
    AdjointEquivalenceLaws
      (F := (Bicategory.Prod.sectR (B := Carrier h.laws₁) D.unit
        (Carrier h.laws₁)).toPseudofunctor.comp (tensor h.laws₂))
      (G := Pseudofunctor.id (Carrier h.laws₁))
      (fun a => D.left a) (fun _ _ f => cellIso h.laws₁ (.leftNat f))
      (fun a => D.leftInv a) (fun _ _ f => cellIso h.laws₁ (.leftInvNat f))
      (fun a => cellIso h.laws₁ (.leftUnit₂ a)) (fun a => cellIso h.laws₁ (.leftCounit a)) := by
  have k := D.cellTypes.freeOps_laws₃_left
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ η
    have e := congrArg h.value (k.1.1 (l₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.1.2.1 (l₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.1.2.2 (l₁ f) (l₁ g))
    exact e
  · intro _ _ _ _ η
    have e := congrArg h.value (k.2.1.1 (l₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.2.1.2.1 (l₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.2.1.2.2 (l₁ f) (l₁ g))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.1 (l₁ f))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.1 (l₁ f))
    exact e
  · intro a
    refine Iso.ext ?_
    have e := congrArg h.value (congrArg Iso.hom (k.2.2.2.2 (l₀ a)))
    exact e

set_option maxHeartbeats 2000000 in
/-- The right unitors of sound operations are an adjoint equivalence. -/
theorem laws₃_right :
    AdjointEquivalenceLaws
      (F := (Bicategory.Prod.sectL (Carrier h.laws₁) (C := Carrier h.laws₁)
        D.unit).toPseudofunctor.comp (tensor h.laws₂))
      (G := Pseudofunctor.id (Carrier h.laws₁))
      (fun a => D.right a) (fun _ _ f => cellIso h.laws₁ (.rightNat f))
      (fun a => D.rightInv a) (fun _ _ f => cellIso h.laws₁ (.rightInvNat f))
      (fun a => cellIso h.laws₁ (.rightUnit₂ a)) (fun a => cellIso h.laws₁ (.rightCounit a)) := by
  have k := D.cellTypes.freeOps_laws₃_right
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ η
    have e := congrArg h.value (k.1.1 (l₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.1.2.1 (l₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.1.2.2 (l₁ f) (l₁ g))
    exact e
  · intro _ _ _ _ η
    have e := congrArg h.value (k.2.1.1 (l₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.2.1.2.1 (l₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.2.1.2.2 (l₁ f) (l₁ g))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.1 (l₁ f))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.1 (l₁ f))
    exact e
  · intro a
    refine Iso.ext ?_
    have e := congrArg h.value (congrArg Iso.hom (k.2.2.2.2 (l₀ a)))
    exact e

set_option maxHeartbeats 2000000 in
/-- The braidings of sound operations are an adjoint equivalence. -/
theorem laws₃_braid :
    AdjointEquivalenceLaws (F := tensor h.laws₂)
      (G := (Bicategory.Prod.swap (Carrier h.laws₁) (Carrier h.laws₁)).toPseudofunctor.comp
        (tensor h.laws₂))
      (fun X => D.braid X.1 X.2) (fun _ _ f => cellIso h.laws₁ (.braidNat f.1 f.2))
      (fun X => D.braidInv X.1 X.2) (fun _ _ f => cellIso h.laws₁ (.braidInvNat f.1 f.2))
      (fun X => cellIso h.laws₁ (.braidUnit X.1 X.2))
      (fun X => cellIso h.laws₁ (.braidCounit X.1 X.2)) := by
  have k := D.cellTypes.freeOps_laws₃_braid
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ η
    have e := congrArg h.value (k.1.1 (pair₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.1.2.1 (pair₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.1.2.2 (pair₁ f) (pair₁ g))
    exact e
  · intro _ _ _ _ η
    have e := congrArg h.value (k.2.1.1 (pair₂ η))
    exact e
  · intro a
    have e := congrArg h.value (k.2.1.2.1 (pair₀ a))
    exact e
  · intro _ _ _ f g
    have e := congrArg h.value (k.2.1.2.2 (pair₁ f) (pair₁ g))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.1 (pair₁ f))
    exact e
  · intro _ _ f
    have e := congrArg h.value (k.2.2.2.1 (pair₁ f))
    exact e
  · intro a
    refine Iso.ext ?_
    have e := congrArg h.value (congrArg Iso.hom (k.2.2.2.2 (pair₀ a)))
    exact e

/-- Sound operations satisfy the third layer of laws. -/
theorem laws₃ : Laws₃ h.laws₂ :=
  ⟨h.laws₃_assoc, h.laws₃_left, h.laws₃_right, h.laws₃_braid⟩

end ComplementaryLemmas.SymOps.IsSound
