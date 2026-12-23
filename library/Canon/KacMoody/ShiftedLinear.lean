/-
The scalars on the shifted 1-morphisms of the 2-category of Khovanov and Lauda.
-/
import Canon.Bicategory.Shifted
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.KacMoody.Grading

/-!
# The 2-category of shifted 1-morphisms of `U` is `k`-linear

In the 2-category `U` of Khovanov and Lauda the 2-morphisms of each degree form a `k`-submodule,
so the 2-morphisms of degree zero between shifted 1-morphisms form `k`-modules and the bicategory
of shifted 1-morphisms is `k`-linear.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

variable [Fact (IsBubbleCompatible α h Q c)]

/-- A scalar multiple of a 2-morphism of `U` that is homogeneous of degree `n` is homogeneous
of degree `n`. -/
theorem U.smul_mem_deg {a b : U k α h Q c} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g}
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n) :
    r • x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n :=
  Submodule.smul_mem (PresentedBicategory.Hom₂.degree _ _ _ _ _ n) r hx

/-- The shifted 1-morphisms of `U` form `k`-linear categories. -/
instance U.shiftedHomLinear : letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ a b : Shifted (U k α h Q c), Linear k (a ⟶ b) := fun a b =>
  letI := U.grading k α h Q c C hα hQ0 hQ
  { homModule := fun f g =>
      letI : SMul k (f ⟶ g) := ⟨fun r x => ⟨r • x.1, U.smul_mem_deg r x.2⟩⟩
      Function.Injective.module k (AddSubgroup.subtype _) Subtype.val_injective fun _ _ => rfl
    smul_comp := fun _ _ _ r x y => Subtype.ext (Linear.smul_comp _ _ _ r x.1 y.1)
    comp_smul := fun _ _ _ x r y => Subtype.ext (Linear.comp_smul _ _ _ x.1 r y.1) }

/-- Whiskering on the left in `U` commutes with scalars. -/
theorem U.whiskerLeft_smul {a b d : U k α h Q c} (f : a ⟶ b) {g g' : b ⟶ d} (r : k)
    (η : g ⟶ g') : f ◁ (r • η) = r • f ◁ η :=
  PresentedBicategory.Hom₂.whisker_smul [] f.1 f.2 rfl rfl r η

/-- Whiskering on the right in `U` commutes with scalars. -/
theorem U.smul_whiskerRight {a b d : U k α h Q c} {f f' : a ⟶ b} (r : k) (η : f ⟶ f')
    (g : b ⟶ d) : (r • η) ▷ g = r • η ▷ g :=
  PresentedBicategory.Hom₂.whisker_smul g.1 [] rfl (List.append_nil _) (List.append_nil _) r η

/-- Whiskering of shifted 1-morphisms of `U` is `k`-linear. -/
instance U.shiftedBicategoryLinear :
    letI := U.grading k α h Q c C hα hQ0 hQ
    BicategoryLinear k (Shifted (U k α h Q c)) := by
  letI := U.grading k α h Q c C hα hQ0 hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LocallyPreadditive.whiskerLeft_add
  · intro _ _ _ f _ _ r η
    exact Subtype.ext (U.whiskerLeft_smul f.1 r η.1)
  · exact LocallyPreadditive.add_whiskerRight
  · intro _ _ _ _ _ r η g
    exact Subtype.ext (U.smul_whiskerRight r η.1 g.1)

end KacMoody
