import Canon.AltlandZirnbauer.SymmetryClass

/-!
# The tenfold way
-/

noncomputable section

namespace AltlandZirnbauer

/-- The tenfold way: the square of a lift of an antiunitary element is a sign which is independent
of the lift, the symmetry classes are in bijection with the ten Cartan labels by means of the
subgroup and these signs, and the two classes without antiunitary elements are A and AIII.

Catalogue: qt-thm-w-tenfold-way-classification-of-free-fermion-symme
First proved or stated (we believe): Altland, Zirnbauer (1997), Nonstandard symmetry classes in mesoscopic normal-superconducting hybrid structures; Heinzner, Huckleberry, Zirnbauer (2005), Symmetry classes of disordered fermions; Freed, Moore (2013), Twisted equivariant matter [this formulation]. -/
theorem tenfold_way :
    (∀ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) (g : A),
      restrictedSign A g = -1 → ∃! ε : ℤˣ, τ.HasLiftSquare g ε) ∧
    Nat.card SymmetryClass = 10 ∧
    (∃ e : SymmetryClass ≃ CartanLabel,
      (∀ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) (L : CartanLabel),
        L.Describes A τ ↔ e (SymmetryClass.mk A τ) = L) ∧
      ∀ x : SymmetryClass,
        (∀ g ∈ x.1, antiunitarySign g = 1) ↔ e x = .A ∨ e x = .AIII) ∧
    Nat.card {x : SymmetryClass // ∀ g ∈ x.1, antiunitarySign g = 1} = 2 := sorry

end AltlandZirnbauer
