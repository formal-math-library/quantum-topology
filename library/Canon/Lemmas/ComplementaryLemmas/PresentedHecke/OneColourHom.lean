import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.OneColourGrading

/-!
# Morphisms between the unit and a strand in a model with one colour

In a model of the Soergel calculus with one colour in which every morphism is a combination of
graphs, the morphisms between the unit and a strand are the multiples of the dots by polynomials,
and the endomorphisms of a strand are a polynomial plus a broken strand.

## Main results

* `ComplementaryLemmas.SoergelCalculus.exists_box`
* `ComplementaryLemmas.SoergelCalculus.exists_endDot_comp`
* `ComplementaryLemmas.SoergelCalculus.exists_comp_startDot`
* `ComplementaryLemmas.SoergelCalculus.exists_polyLeft_add`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel cs}

variable (D) in
/-- The boxes as a linear map. -/
def boxLinear : SymmetricAlgebra k (Dual k h) →ₗ[k] (𝟙_ D.C ⟶ 𝟙_ D.C) := D.gens.box.toLinearMap

/-- The definition of `boxLinear`. -/
theorem boxLinear_apply (f : SymmetricAlgebra k (Dual k h)) : boxLinear D f = D.gens.box f := rfl

/-- A polynomial at the left of an end dot stands beside nothing. -/
theorem polyLeft_comp_endDot (f : SymmetricAlgebra k (Dual k h)) (s : B) :
    D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.endDot s =
      D.gens.endDot s ≫ (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) := by
  rw [polyLeft_comp, polyLeft_unit]

/-- A polynomial below a start dot stands at the left of its strand. -/
theorem startDot_comp_polyLeft (f : SymmetricAlgebra k (Dual k h)) (s : B) :
    D.gens.startDot s ≫ D.gens.polyLeft f (D.gens.obj s) =
      (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s := by
  rw [← polyLeft_comp, polyLeft_unit]

variable [Subsingleton B] (hD : IsSpannedByGraphs D) (hd : P.IsDemazureSurjective) (s : B)

include hD hd s

/-- The endomorphisms of the unit are the polynomials. -/
theorem exists_box (φ : 𝟙_ D.C ⟶ 𝟙_ D.C) : ∃ f, D.gens.box f = φ := by
  have h1 : φ ∈ rooted D s [] := by rw [rooted_eq_top hD hd s []]; trivial
  exact h1

/-- The morphisms from a strand to the unit are the multiples of the end dot. -/
theorem exists_endDot_comp (φ : D.gens.obj s ⟶ 𝟙_ D.C) :
    ∃ f, D.gens.endDot s ≫ (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) = φ := by
  let N := LinearMap.range (Linear.leftComp k (𝟙_ D.C) (D.gens.endDot s) ∘ₗ boxLinear D)
  have h1 : φ ∈ trees D s [] := by rw [trees_eq_top hD hd s []]; trivial
  have h2 : φ ∈ N := by
    refine (Submodule.span_le (p := N)).2 ?_ h1
    rintro _ ⟨f⟩
    exact ⟨f, (polyLeft_comp_endDot f s).symm⟩
  exact h2

/-- The endomorphisms of a strand are a polynomial plus a broken strand. -/
theorem exists_polyLeft_add (φ : D.gens.obj s ⟶ D.gens.obj s) :
    ∃ f g, D.gens.polyLeft f (D.gens.obj s) +
      D.gens.endDot s ≫ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s = φ := by
  let F : SymmetricAlgebra k (Dual k h) →ₗ[k] (D.gens.obj s ⟶ D.gens.obj s) :=
    leftOf D (D.gens.obj s) ∘ₗ boxLinear D
  let F' : SymmetricAlgebra k (Dual k h) →ₗ[k] (D.gens.obj s ⟶ D.gens.obj s) :=
    Linear.leftComp k _ (D.gens.endDot s) ∘ₗ Linear.rightComp k _ (D.gens.startDot s) ∘ₗ boxLinear D
  have hF (f) : F f = D.gens.polyLeft f (D.gens.obj s) := rfl
  have hF' (g) : F' g = D.gens.endDot s ≫ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s :=
    rfl
  have h1 : φ ≫ (ρ_ _).inv ∈ trees D s [s] := by rw [trees_eq_top hD hd s [s]]; trivial
  let N := LinearMap.range F ⊔ LinearMap.range F'
  have h2 : φ ∈ N := by
    have := (Submodule.span_le (p := N.comap
      (Linear.rightComp k _ (show D.gens.wordObj [s] ⟶ D.gens.obj s from (ρ_ _).hom)))).2 ?_ h1
    · change (φ ≫ (ρ_ _).inv) ≫ (ρ_ _).hom ∈ N at this
      rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    · rintro _ (- | ⟨f, ⟨g⟩⟩)
      change grow D f _ (D.gens.polyLeft g (D.gens.obj s) ≫ D.gens.endDot s) ≫ (ρ_ _).hom ∈ N
      have h3 (d : SymmetricAlgebra k (Dual k h)) : D.gens.polyLeft f (D.gens.obj s) ≫
          D.gens.endDot s ≫ (D.gens.box d : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s =
            D.gens.endDot s ≫ (D.gens.box (d * f) : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s := by
        rw [← Category.assoc, polyLeft_comp_endDot, ← box_comp_box, Category.assoc, Category.assoc]
      rw [grow_endDot_rightUnitor, polyRight_eq D (root_mul_demazure P cs s g),
        Preadditive.comp_add, polyLeft_comp_polyLeft, h3]
      exact add_mem (Submodule.mem_sup_left ⟨_, hF _⟩) (Submodule.mem_sup_right ⟨_, hF' _⟩)
  obtain ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, h3⟩ := Submodule.mem_sup.1 h2
  exact ⟨f, g, h3⟩

/-- The morphisms from the unit to a strand are the multiples of the start dot. -/
theorem exists_comp_startDot (φ : 𝟙_ D.C ⟶ D.gens.obj s) :
    ∃ f, (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s = φ := by
  have h1 : φ ≫ (ρ_ _).inv ∈ rooted D s [s] := by rw [rooted_eq_top hD hd s [s]]; trivial
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.gens.obj s ⟶ D.gens.obj s ⊗ 𝟙_ D.C,
      D.gens.startDot s ≫ ψ = φ ≫ (ρ_ _).inv := by
    obtain ⟨ψ, -, hψ⟩ := h1
    exact ⟨ψ, hψ⟩
  have h2 : D.gens.startDot s ≫ ψ ≫ (ρ_ _).hom = φ := by
    rw [reassoc_of% hψ, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨f, g, hfg⟩ := exists_polyLeft_add hD hd s (ψ ≫ (ρ_ _).hom)
  refine ⟨f + g * SymmetricAlgebra.ι k _ (P.root s), ?_⟩
  rw [← h2, ← hfg, Preadditive.comp_add, startDot_comp_polyLeft, reassoc_of% D.barbell s,
    ← Category.assoc, box_comp_box, ← boxLinear_apply, map_add, Preadditive.add_comp]
  rfl

end ComplementaryLemmas.SoergelCalculus
