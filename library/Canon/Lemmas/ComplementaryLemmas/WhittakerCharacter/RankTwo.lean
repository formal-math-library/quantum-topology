/-
The Whittaker character of the projective line for `PGL₃`.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Tactic.NormNum

/-!
# The Whittaker character of the projective line for `PGL₃`

For `G = PGL₃` over `ℚ` and the projective line, the moduli space of `N`-bundles twisted by `ρ(ω)`
is an affine space of dimension five: its points are the classes of the three entries of a
unipotent matrix, in `H¹(ω)`, `H¹(ω)` and `H¹(ω²)`.  The adjoint torus acts on the entries by the
positive roots, and the Whittaker character takes the entries of the simple roots.  We give the sets
of rational points with these actions, and show that the torus moves points inside a fibre of the
character.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace ComplementaryLemmas.WhittakerCharacter

/-- `T = G_m²`, the adjoint torus of `PGL₃`, with the simple roots `α`, `β` as coordinates. -/
@[reducible]
def torusGrpObj : GrpObj (ℚˣ × ℚˣ) :=
  (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (ℚˣ × ℚˣ))).grp

attribute [local instance] torusGrpObj

/-- `T` acting on `A²` by the simple roots. -/
@[reducible]
def planeModObj : ModObj (ℚˣ × ℚˣ) (ℚ × ℚ) where
  smul := ↾fun p => ((p.1.1 : ℚ) * p.2.1, (p.1.2 : ℚ) * p.2.2)
  one_smul := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, x⟩ => ?_
    change ((1 : ℚ) * x.1, (1 : ℚ) * x.2) = x
    rw [one_mul, one_mul]
  mul_smul := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨s, t⟩, x⟩ => ?_
    change (((s.1 : ℚ) * t.1) * x.1, ((s.2 : ℚ) * t.2) * x.2) =
      ((s.1 : ℚ) * (t.1 * x.1), (s.2 : ℚ) * (t.2 * x.2))
    rw [mul_assoc, mul_assoc]

/-- The points of `Bun_{N,ρ(ω)}` of `ℙ¹` for `G = PGL₃`: the classes in `H¹(ω)`, `H¹(ω)` and
`H¹(ω²) ≅ k³` of the entries of a unipotent matrix. -/
abbrev BunNThree : Type := (ℚ × ℚ) × (Fin 3 → ℚ)

/-- `T` acts on the entries by the roots `α`, `β` and `α + β`. -/
@[reducible]
def bunNThreeModObj : ModObj (ℚˣ × ℚˣ) BunNThree where
  smul := ↾fun p => (((p.1.1 : ℚ) * p.2.1.1, (p.1.2 : ℚ) * p.2.1.2),
    ((p.1.1 : ℚ) * p.1.2) • p.2.2)
  one_smul := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, x⟩ => ?_
    change (((1 : ℚ) * x.1.1, (1 : ℚ) * x.1.2), ((1 : ℚ) * 1) • x.2) = x
    rw [one_mul, one_mul, one_mul, one_smul]
  mul_smul := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨s, t⟩, x⟩ => ?_
    change ((((s.1 : ℚ) * t.1) * x.1.1, ((s.2 : ℚ) * t.2) * x.1.2),
      ((s.1 * t.1 : ℚ) * (s.2 * t.2)) • x.2) = (((s.1 : ℚ) * (t.1 * x.1.1),
        (s.2 : ℚ) * (t.2 * x.1.2)), ((s.1 : ℚ) * s.2) • ((t.1 : ℚ) * t.2) • x.2)
    rw [mul_assoc, mul_assoc, smul_smul, mul_mul_mul_comm]

attribute [local instance] planeModObj bunNThreeModObj

/-- `χ^{glob,I}` for `G = PGL₃` on `ℙ¹`, the two classes in `H¹(ω) ≅ k`. -/
def characterThree : BunNThree ⟶ (ℚ × ℚ : Type) :=
  ↾fun x => x.1

/-- The character is equivariant. -/
theorem isModHom_characterThree : IsModHom (ℚˣ × ℚˣ) characterThree :=
  ⟨rfl⟩

/-- The torus moves points inside a fibre of the character, so no square of the character with an
invariant map, such as the map to the set of orbits, is cartesian. -/
theorem characterThree_not_isPullback {Q Q' : Type} (q : BunNThree ⟶ Q)
    (q' : (ℚ × ℚ : Type) ⟶ Q') (d : Q ⟶ Q')
    (hq : γ[ℚˣ × ℚˣ, BunNThree] ≫ q = snd (ℚˣ × ℚˣ) BunNThree ≫ q) :
    ¬ IsPullback characterThree q q' d := by
  intro h
  let x : BunNThree := (0, fun _ => 1)
  let y : BunNThree := (0, fun _ => 2)
  have hxy : q y = q x := by
    have := ConcreteCategory.congr_hom (CC := fun X ↦ X) hq
      (show (ℚˣ × ℚˣ) ⊗ BunNThree from ((Units.mk0 (2 : ℚ) two_ne_zero, 1), x))
    refine Eq.trans (congrArg (fun z => q z) ?_) this
    change y = (((2 : ℚ) * 0, (1 : ℚ) * 0), ((2 : ℚ) * 1) • fun _ => (1 : ℚ))
    refine Prod.ext (Prod.ext (mul_zero _).symm (mul_zero _).symm) (funext fun _ => ?_)
    change (2 : ℚ) = 2 * 1 * 1
    norm_num
  have e : (↾fun _ : Unit => y) = ↾fun _ : Unit => x :=
    h.hom_ext rfl (ConcreteCategory.hom_ext _ _ fun _ => hxy)
  have := congrFun (congrArg Prod.snd (ConcreteCategory.congr_hom (CC := fun X ↦ X) e ())) 0
  change (2 : ℚ) = 1 at this
  norm_num at this

end ComplementaryLemmas.WhittakerCharacter
