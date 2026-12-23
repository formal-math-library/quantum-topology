/-
The formal associators, unitors and braidings are adjoint equivalences.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.FreeLaws
import Canon.Lemmas.Bicategory.FreeSymmetric.Kernel

/-!
# Adjoint equivalences among the formal composites

The classes of formal composites of 2-cells satisfy the third layer of laws: the associator, the
unitors and the braiding are adjoint equivalences, because their values are.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes

variable (X : CellTypes)

section Values

variable {X} {N : SymmetricMonoidalBicat.{0, 0, 0}} (φ : X.Map (.ofBicat N))

/-- The value of a formal tensor product, as an object of the bicategory. -/
noncomputable abbrev Map.val₀ (a : X.Word) : N.carrier := φ.eval₀ a

/-- The value of a formal composite of 1-cells, as a 1-cell of the bicategory. -/
noncomputable abbrev Map.val₁ {a b : X.Word} (f : X.Path₁ a b) : φ.val₀ a ⟶ φ.val₀ b := φ.eval₁ f

/-- The value of a formal composite of 2-cells, as a 2-cell of the bicategory. -/
noncomputable abbrev Map.val₂ {a b : X.Word} {f g : X.Path₁ a b} (p : X.Path₂ f g) :
    φ.val₁ f ⟶ φ.val₁ g :=
  φ.eval₂ p

/-- The values of a triple of formal tensor products. -/
noncomputable abbrev Map.triple₀ (a : (X.Word × X.Word) × X.Word) :
    (N.carrier × N.carrier) × N.carrier :=
  ((φ.val₀ a.1.1, φ.val₀ a.1.2), φ.val₀ a.2)

/-- The values of a triple of formal composites of 1-cells. -/
noncomputable abbrev Map.triple₁
    {a b : (SymOps.Carrier X.freeOps_laws₁ × SymOps.Carrier X.freeOps_laws₁) ×
      SymOps.Carrier X.freeOps_laws₁} (f : a ⟶ b) : φ.triple₀ a ⟶ φ.triple₀ b :=
  (φ.val₁ f.1.1 ×ₘ φ.val₁ f.1.2) ×ₘ φ.val₁ f.2

/-- The values of a triple of formal composites of 2-cells. -/
noncomputable abbrev Map.triple₂
    {a b : (SymOps.Carrier X.freeOps_laws₁ × SymOps.Carrier X.freeOps_laws₁) ×
      SymOps.Carrier X.freeOps_laws₁} {f g : a ⟶ b} (p₁ : X.Path₂ f.1.1 g.1.1)
    (p₂ : X.Path₂ f.1.2 g.1.2) (p₃ : X.Path₂ f.2 g.2) : φ.triple₁ f ⟶ φ.triple₁ g :=
  (φ.val₂ p₁ ×ₘ φ.val₂ p₂) ×ₘ φ.val₂ p₃

/-- The values of a pair of formal tensor products. -/
noncomputable abbrev Map.pair₀ (a : X.Word × X.Word) : N.carrier × N.carrier :=
  (φ.val₀ a.1, φ.val₀ a.2)

/-- The values of a pair of formal composites of 1-cells. -/
noncomputable abbrev Map.pair₁
    {a b : SymOps.Carrier X.freeOps_laws₁ × SymOps.Carrier X.freeOps_laws₁} (f : a ⟶ b) :
    φ.pair₀ a ⟶ φ.pair₀ b :=
  φ.val₁ f.1 ×ₘ φ.val₁ f.2

/-- The values of a pair of formal composites of 2-cells. -/
noncomputable abbrev Map.pair₂
    {a b : SymOps.Carrier X.freeOps_laws₁ × SymOps.Carrier X.freeOps_laws₁} {f g : a ⟶ b}
    (p₁ : X.Path₂ f.1 g.1) (p₂ : X.Path₂ f.2 g.2) : φ.pair₁ f ⟶ φ.pair₁ g :=
  φ.val₂ p₁ ×ₘ φ.val₂ p₂

end Values

set_option maxHeartbeats 2000000 in
/-- The formal associators are an adjoint equivalence. -/
theorem freeOps_laws₃_assoc :
    AdjointEquivalenceLaws (F := tensorLeftAssoc (SymOps.tensor X.freeOps_laws₂))
      (G := tensorRightAssoc (SymOps.tensor X.freeOps_laws₂))
      (fun X => .assoc X.1.1 X.1.2 X.2)
      (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.assocNat f.1.1 f.1.2 f.2))
      (fun X => .assocInv X.1.1 X.1.2 X.2)
      (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.assocInvNat f.1.1 f.1.2 f.2))
      (fun Y => SymOps.cellIso X.freeOps_laws₁ (.assocUnit Y.1.1 Y.1.2 Y.2))
      (fun Y => SymOps.cellIso X.freeOps_laws₁ (.assocCounit Y.1.1 Y.1.2 Y.2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro a b f g ⟨⟨⟨p₁⟩, ⟨p₂⟩⟩, ⟨p₃⟩⟩
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.1.1
      (φ.triple₂ (f := f) (g := g) p₁ p₂ p₃)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.1.2.1 (φ.triple₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.1.2.2 (φ.triple₁ f) (φ.triple₁ g)
    exact h
  · rintro a b f g ⟨⟨⟨p₁⟩, ⟨p₂⟩⟩, ⟨p₃⟩⟩
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.2.1.1
      (φ.triple₂ (f := f) (g := g) p₁ p₂ p₃)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.2.1.2.1 (φ.triple₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.2.1.2.2 (φ.triple₁ f) (φ.triple₁ g)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.2.2.1 (φ.triple₁ f)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.tensor.associator.adjointEquivalenceLaws.2.2.2.1 (φ.triple₁ f)
    exact h
  · intro a
    refine Iso.ext (Quot.sound fun N φ => ?_)
    have h := congrArg Iso.hom (N.tensor.associator.adjointEquivalenceLaws.2.2.2.2 (φ.triple₀ a))
    exact h

set_option maxHeartbeats 2000000 in
/-- The formal left unitors are an adjoint equivalence. -/
theorem freeOps_laws₃_left :
    AdjointEquivalenceLaws
      (F := (Bicategory.Prod.sectR (B := SymOps.Carrier X.freeOps_laws₁) Word.unit
        (SymOps.Carrier X.freeOps_laws₁)).toPseudofunctor.comp (SymOps.tensor X.freeOps_laws₂))
      (G := Pseudofunctor.id (SymOps.Carrier X.freeOps_laws₁))
      (fun a => .left a) (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.leftNat f))
      (fun a => .leftInv a) (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.leftInvNat f))
      (fun a => SymOps.cellIso X.freeOps_laws₁ (.leftUnit₂ a))
      (fun a => SymOps.cellIso X.freeOps_laws₁ (.leftCounit a)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro a b f g ⟨p⟩
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.1.1 (φ.val₂ p)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.1.2.1 (φ.val₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.1.2.2 (φ.val₁ f) (φ.val₁ g)
    exact h
  · rintro a b f g ⟨p⟩
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.2.1.1 (φ.val₂ p)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.2.1.2.1 (φ.val₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.2.1.2.2 (φ.val₁ f) (φ.val₁ g)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.2.2.1 (φ.val₁ f)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.unit.leftUnitor.adjointEquivalenceLaws.2.2.2.1 (φ.val₁ f)
    exact h
  · intro a
    refine Iso.ext (Quot.sound fun N φ => ?_)
    have h := congrArg Iso.hom (N.unit.leftUnitor.adjointEquivalenceLaws.2.2.2.2 (φ.val₀ a))
    exact h

set_option maxHeartbeats 2000000 in
/-- The formal right unitors are an adjoint equivalence. -/
theorem freeOps_laws₃_right :
    AdjointEquivalenceLaws
      (F := (Bicategory.Prod.sectL (SymOps.Carrier X.freeOps_laws₁)
        (C := SymOps.Carrier X.freeOps_laws₁) Word.unit).toPseudofunctor.comp
        (SymOps.tensor X.freeOps_laws₂))
      (G := Pseudofunctor.id (SymOps.Carrier X.freeOps_laws₁))
      (fun a => .right a) (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.rightNat f))
      (fun a => .rightInv a) (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.rightInvNat f))
      (fun a => SymOps.cellIso X.freeOps_laws₁ (.rightUnit₂ a))
      (fun a => SymOps.cellIso X.freeOps_laws₁ (.rightCounit a)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro a b f g ⟨p⟩
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.1.1 (φ.val₂ p)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.1.2.1 (φ.val₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.1.2.2 (φ.val₁ f) (φ.val₁ g)
    exact h
  · rintro a b f g ⟨p⟩
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.2.1.1 (φ.val₂ p)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.2.1.2.1 (φ.val₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.2.1.2.2 (φ.val₁ f) (φ.val₁ g)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.2.2.1 (φ.val₁ f)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := N.unit.rightUnitor.adjointEquivalenceLaws.2.2.2.1 (φ.val₁ f)
    exact h
  · intro a
    refine Iso.ext (Quot.sound fun N φ => ?_)
    have h := congrArg Iso.hom (N.unit.rightUnitor.adjointEquivalenceLaws.2.2.2.2 (φ.val₀ a))
    exact h

set_option maxHeartbeats 2000000 in
/-- The formal braidings are an adjoint equivalence. -/
theorem freeOps_laws₃_braid :
    AdjointEquivalenceLaws (F := SymOps.tensor X.freeOps_laws₂)
      (G := (Bicategory.Prod.swap (SymOps.Carrier X.freeOps_laws₁)
        (SymOps.Carrier X.freeOps_laws₁)).toPseudofunctor.comp (SymOps.tensor X.freeOps_laws₂))
      (fun X => .braid X.1 X.2)
      (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.braidNat f.1 f.2))
      (fun X => .braidInv X.1 X.2)
      (fun _ _ f => SymOps.cellIso X.freeOps_laws₁ (.braidInvNat f.1 f.2))
      (fun Y => SymOps.cellIso X.freeOps_laws₁ (.braidUnit Y.1 Y.2))
      (fun Y => SymOps.cellIso X.freeOps_laws₁ (.braidCounit Y.1 Y.2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro a b f g ⟨⟨p₁⟩, ⟨p₂⟩⟩
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).1.1
      (φ.pair₂ (f := f) (g := g) p₁ p₂)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).1.2.1 (φ.pair₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).1.2.2 (φ.pair₁ f) (φ.pair₁ g)
    exact h
  · rintro a b f g ⟨⟨p₁⟩, ⟨p₂⟩⟩
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).2.1.1
      (φ.pair₂ (f := f) (g := g) p₁ p₂)
    exact h
  · intro a
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).2.1.2.1 (φ.pair₀ a)
    exact h
  · intro a b c f g
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).2.1.2.2 (φ.pair₁ f) (φ.pair₁ g)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).2.2.1 (φ.pair₁ f)
    exact h
  · intro a b f
    refine Quot.sound fun N φ => ?_
    have h := (Equivalence.adjointEquivalenceLaws N.str.braiding).2.2.2.1 (φ.pair₁ f)
    exact h
  · intro a
    refine Iso.ext (Quot.sound fun N φ => ?_)
    have h := congrArg Iso.hom
      ((Equivalence.adjointEquivalenceLaws N.str.braiding).2.2.2.2 (φ.pair₀ a))
    exact h

/-- The classes of formal composites satisfy the third layer of laws. -/
theorem freeOps_laws₃ : SymOps.Laws₃ X.freeOps_laws₂ :=
  ⟨X.freeOps_laws₃_assoc, X.freeOps_laws₃_left, X.freeOps_laws₃_right, X.freeOps_laws₃_braid⟩

end CellTypes

end ComplementaryLemmas
