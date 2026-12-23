/-
The Müger centre of the Drinfeld centre.
-/
import Canon.Lemmas.Center.InductionCoend
import Canon.Lemmas.Center.Transparent
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The Müger centre of the Drinfeld centre is trivial

`Canon.Lemmas.Center.Transparent` shows that an object of Mathlib's centre `Center C` whose
double braiding with every object is the identity is a finite direct sum of copies of the
unit object, as soon as every object of `C` carries a free half-braiding. This file restates
the result for the notions of the library: `TensorCat.HasTrivialMugerCenter` of
`TensorCat.DrinfeldCenter C`. The free half-braidings are supplied by conjugation coends
(`CategoryTheory.ConjCoend`), which exist in a finite split semisimple rigid category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace CenterTransparent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- In a category with left duals, a conjugation coend of `V`, as an object of the centre, is a
free half-braiding on `V`. -/
theorem isFreeHalfBraiding_of_conjCoend {V : C} (K : ConjCoend V) :
    IsFreeHalfBraiding V K.center
      { app := K.u
        naturality := fun _ _ f => K.u_natural f } := by
  refine ⟨fun W U => ?_, fun T n => ⟨K.desc₀ n.app fun f => n.naturality f, fun W => ?_⟩⟩
  · have h := K.u_β W U
    dsimp only [ConjCoend.halfBraiding_β_hom]
    rw [reassoc_of% h]
    simp
  · exact (K.u_desc₀ n.app (fun f => n.naturality f) W).symm

/-- If every object has a conjugation coend, every object carries a free half-braiding. -/
theorem exists_isFreeHalfBraiding_of_conjCoend (hK : ∀ V : C, Nonempty (ConjCoend V)) (V : C) :
    ∃ (F : Center C) (u : tensorLeft V ⟶ tensorRight F.1), IsFreeHalfBraiding V F u :=
  ⟨(hK V).some.center, _, isFreeHalfBraiding_of_conjCoend (hK V).some⟩

end CenterTransparent

namespace TensorCat

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A transparent object of the Drinfeld centre centralizes every object of Mathlib's centre,
in terms of half-braidings. -/
theorem halfBraiding_comp_of_mugerCenter (A : DrinfeldCenter C)
    (hA : mugerCenter (DrinfeldCenter C) A) (F : Center C) :
    ((show Center C from A).2.β F.1).hom ≫ (F.2.β (show Center C from A).1).hom =
      𝟙 ((show Center C from A).1 ⊗ F.1) :=
  congrArg (forget C).map (hA (show DrinfeldCenter C from F) trivial)

variable [Preadditive C] [MonoidalPreadditive C]

/-- **Trivial Müger centre of the Drinfeld centre.** Let `C` be a monoidal preadditive category
in which the unit object splits off from every object, the two actions of the endomorphisms of
the unit object agree, and every object carries a free half-braiding. Then every transparent
object of the Drinfeld centre of `C` is a finite direct sum of copies of its unit object. -/
theorem hasTrivialMugerCenter_of_free
    (hfree : ∀ V : C, ∃ (F : Center C) (u : tensorLeft V ⟶ tensorRight F.1),
      CenterTransparent.IsFreeHalfBraiding V F u)
    (hsplit : ∀ W : C, Nonempty (CenterTransparent.UnitSplitting W))
    (hc : ∀ (V : C) (c : 𝟙_ C ⟶ 𝟙_ C),
      V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V) :
    HasTrivialMugerCenter (DrinfeldCenter C) := by
  intro A hA
  obtain ⟨n, ι, π, h1, h2, h3⟩ := CenterTransparent.exists_unit_decomposition_of_centralize
    hfree hsplit hc (show Center C from A) (halfBraiding_comp_of_mugerCenter A hA)
  let b : Bicone (fun _ : Fin n => 𝟙_ (DrinfeldCenter C)) :=
    { pt := A
      π := π
      ι := ι
      ι_π := fun s t => by
        by_cases h : s = t
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact h1 s
        · rw [dif_neg h]
          refine hom_ext ?_
          rw [forget_map_zero]
          exact h2 s t h }
  refine ⟨n, b, ⟨isBilimitOfTotal b (hom_ext ?_)⟩, ⟨Iso.refl _⟩⟩
  rw [Functor.map_sum]
  exact h3

/-- **Trivial Müger centre of the Drinfeld centre, over a split semisimple family.** Let `X`
be a Hom-orthogonal family of objects with scalar endomorphisms in a monoidal linear category,
such that every object is a finite direct sum of members of the family and the unit object is
isomorphic to a member. If every object carries a free half-braiding, then every transparent
object of the Drinfeld centre is a finite direct sum of copies of its unit object. -/
theorem hasTrivialMugerCenter_of_free_of_family {k : Type*} [Semiring k] [Linear k C]
    [MonoidalLinear k C] {ι : Type*} {X : ι → C} (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hd : ∀ Z : C, Nonempty (Decomposition X Z)) (i₀ : ι) (e₀ : X i₀ ≅ 𝟙_ C)
    (hfree : ∀ V : C, ∃ (F : Center C) (u : tensorLeft V ⟶ tensorRight F.1),
      CenterTransparent.IsFreeHalfBraiding V F u) :
    HasTrivialMugerCenter (DrinfeldCenter C) := by
  have h₁ : ∀ c : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, c = a • 𝟙 (𝟙_ C) := by
    intro c
    obtain ⟨a, ha⟩ := hs i₀ (e₀.hom ≫ c ≫ e₀.inv)
    refine ⟨a, ?_⟩
    have : c = e₀.inv ≫ (e₀.hom ≫ c ≫ e₀.inv) ≫ e₀.hom := by simp
    rw [this, ha]
    simp
  exact hasTrivialMugerCenter_of_free hfree
    (fun W => CenterTransparent.nonempty_unitSplitting_of_decomposition o i₀ e₀ (hd W).some)
    (CenterTransparent.whiskerLeft_comp_eq_of_scalar h₁)

/-- **Trivial Müger centre of the Drinfeld centre, from conjugation coends.** Let `X` be a
Hom-orthogonal family of objects with scalar endomorphisms in a monoidal linear category with
left duals, such that every object is a finite direct sum of members of the family and the
unit object is isomorphic to a member. If every object has a conjugation coend, then every
transparent object of the Drinfeld centre is a finite direct sum of copies of its unit
object. -/
theorem hasTrivialMugerCenter_of_conjCoend [LeftRigidCategory C] {k : Type*} [Semiring k]
    [Linear k C] [MonoidalLinear k C] {ι : Type*} {X : ι → C} (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hd : ∀ Z : C, Nonempty (Decomposition X Z)) (i₀ : ι) (e₀ : X i₀ ≅ 𝟙_ C)
    (hK : ∀ V : C, Nonempty (ConjCoend V)) :
    HasTrivialMugerCenter (DrinfeldCenter C) :=
  hasTrivialMugerCenter_of_free_of_family o hs hd i₀ e₀
    (CenterTransparent.exists_isFreeHalfBraiding_of_conjCoend hK)

/-- **The Müger centre of the Drinfeld centre of a split semisimple rigid category is trivial.**
Let `C` be a rigid monoidal linear category with finite direct sums and `X` a finite
Hom-orthogonal family of objects with scalar endomorphisms such that every object is a finite
direct sum of members of the family, and the unit object is isomorphic to a member. Then every
transparent object of the Drinfeld centre of `C` is a finite direct sum of copies of its unit
object. The conjugation coend of `V` is the induced object `⨁ᵢ (X i)ᘁ ⊗ V ⊗ X i`. -/
theorem hasTrivialMugerCenter_of_isSplitSemisimple [RigidCategory C] [HasFiniteBiproducts C]
    {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C] {ι : Type*} [Fintype ι]
    {X : ι → C} (h : CenterInduction.IsSplitSemisimple k X) (i₀ : ι) (e₀ : X i₀ ≅ 𝟙_ C) :
    HasTrivialMugerCenter (DrinfeldCenter C) :=
  hasTrivialMugerCenter_of_conjCoend h.orth h.scalar h.decomp i₀ e₀
    fun V => ⟨CenterInduction.conjCoend (fun i => (X i)ᘁ) V h⟩

end DrinfeldCenter

end TensorCat
