/-
Surfaces with a summand that decomposes through the unit are spanned by their other summands.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The neck step from a decomposition of a summand

When the identity of an object `R` is, for the values, a finite combination of composites through
the unit, every object isomorphic to `S' ⊗ R` is spanned by finitely many copies of `S'`.  For
decorated surfaces this removes a summand, and it is the neck step as soon as every surface
without first cohomology splits off such a summand with a drop of complexity.

## Main results

* `DGGPR.Spanning.spansBeside_of_summand`: the transport of a decomposition to a summand.
* `DGGPR.Spanning.exists_spansBeside_of_summands`: the neck step from splittings off.
* `DGGPR.Spanning.neck_of_rowSphere`: the neck step from decompositions of spheres with a row.
-/

open CategoryTheory MonoidalCategory DGGPR.Universal

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C} {k : Type w} [Field k]
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- The identity of `R` is, for the values beside every object, the combination with coefficients
`c` of the composites `f a ≫ G a` through the unit. -/
def IsUnitDecomposition (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) {R : Cob L} {ι : Type*} [Fintype ι]
    (f : ι → (R ⟶ 𝟙_ (Cob L))) (G : ι → (𝟙_ (Cob L) ⟶ R)) (c : ι → k) : Prop :=
  ∀ (B : Cob L) (x : 𝟙_ (Cob L) ⟶ R ⊗ B) (y : R ⊗ B ⟶ 𝟙_ (Cob L)),
    τ (x ≫ y) = ∑ a, c a * τ (x ≫ (f a ≫ G a) ▷ B ≫ y)

/-- A decomposition of a summand through the unit gives spanning by the other summand. -/
theorem spansBeside_of_summand {S S' R : Cob L} (e : S' ⊗ R ≅ S) {ι : Type*} [Fintype ι]
    {f : ι → (R ⟶ 𝟙_ (Cob L))} {G : ι → (𝟙_ (Cob L) ⟶ R)} {c : ι → k}
    (h : IsUnitDecomposition τ f G c) :
    SpansBeside τ fun a => (ρ_ S').inv ≫ S' ◁ G a ≫ e.hom := by
  refine spansBeside_of_value (fun a => e.inv ≫ S' ◁ f a ≫ (ρ_ S').hom) c fun B x y => ?_
  let T : S ⊗ B ≅ R ⊗ (S' ⊗ B) := whiskerRightIso (e.symm ≪≫ β_ S' R) B ≪≫ α_ R S' B
  have key : ∀ a, T.hom ≫ (f a ≫ G a) ▷ (S' ⊗ B) ≫ T.inv =
      ((e.inv ≫ S' ◁ f a ≫ (ρ_ S').hom) ≫ (ρ_ S').inv ≫ S' ◁ G a ≫ e.hom) ▷ B := by
    intro a
    simp only [T, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Iso.symm_hom, Iso.symm_inv, Category.assoc, associator_inv_naturality_left_assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    congr 1
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
    simp [MonoidalCategory.whiskerLeft_comp]
  have := h (S' ⊗ B) (x ≫ T.hom) (T.inv ≫ y)
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at this
  refine this.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [← key a]
  simp only [Category.assoc]

/-- **The neck step from splittings off.** If every surface that the step treats has a summand
with a decomposition through the unit and an other summand of smaller complexity, finitely many
surfaces of smaller complexity span it. -/
theorem exists_spansBeside_of_summands {S : DecoratedSurface C}
    (h : ∃ (S' R : DecoratedSurface C), Nonempty (SurfaceIso (S'.sum R) S) ∧
      complexity S' < complexity S ∧
      ∃ (n : ℕ) (f : Fin n → ((⟨R⟩ : Cob L) ⟶ 𝟙_ (Cob L)))
        (G : Fin n → (𝟙_ (Cob L) ⟶ ⟨R⟩)) (c : Fin n → k), IsUnitDecomposition τ f G c) :
    ∃ (n : ℕ) (Q : Fin n → DecoratedSurface C) (H : ∀ a, (⟨Q a⟩ : Cob L) ⟶ ⟨S⟩),
      SpansBeside τ H ∧ ∀ a, complexity (Q a) < complexity S := by
  obtain ⟨S', R, ⟨g⟩, hlt, n, f, G, c, hc⟩ := h
  exact ⟨n, fun _ => S', _,
    spansBeside_of_summand (S' := ⟨S'⟩) (Cob.isoMk (S := ⟨S'.sum R⟩) (T := ⟨S⟩) g) hc,
    fun _ => hlt⟩

/-- **The neck step from spheres with a row.** If every sphere with a row that has a projective
colour decomposes through the unit, a surface with projective points and without first
cohomology is spanned by finitely many surfaces of smaller complexity. -/
theorem neck_of_rowSphere
    (hdec : ∀ row : List (C × Bool), (∃ a ∈ row, Projective a.1) →
      ∃ (n : ℕ) (f : Fin n → ((⟨rowSphere row⟩ : Cob L) ⟶ 𝟙_ (Cob L)))
        (G : Fin n → (𝟙_ (Cob L) ⟶ ⟨rowSphere row⟩)) (c : Fin n → k),
          IsUnitDecomposition τ f G c)
    (S : DecoratedSurface C) (hP : HasProjectivePoints S) (hb : betti S = 0)
    (hne : Nonempty S.surface.carrier) :
    ∃ (n : ℕ) (Q : Fin n → DecoratedSurface C) (H : ∀ a, (⟨Q a⟩ : Cob L) ⟶ ⟨S⟩),
      SpansBeside τ H ∧ ∀ a, complexity (Q a) < complexity S := by
  obtain ⟨S', row, hg, hlt, hrow⟩ := exists_surfaceIso_sum_rowSphere hP hb hne
  exact exists_spansBeside_of_summands ⟨S', _, hg, hlt, hdec row hrow⟩

end DGGPR.Spanning

end
