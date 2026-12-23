import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.ShapeFamilies
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The bimodules among the families on another shape

Let `S` be a simplicial set over the interval with a section, onto which it retracts in the
direction of the arrows.  Then the bimodules are a reflective part of the families on `S`, over the
nerve of the opposite of `Δᵐ`: the reflection is restriction along the section.

## Main results

* `Checks.MoritaMapping.exists_transformation_toBimodules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C S : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {π : S ⟶ interval.{u}} {M : Set (S _⦋1⦌)}

/-- A homotopy of a simplicial set, as a map of the products with a cylinder. -/
def alongHomotopy (H : S ⊗ Δ[1] ⟶ S) (X : SSet.{u}) : S ⊗ (X ⊗ Δ[1]) ⟶ S ⊗ X :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _)

theorem whiskerLeft_alongHomotopy (H : S ⊗ Δ[1] ⟶ S) {X Y : SSet.{u}} (g : X ⟶ Y) :
    S ◁ (g ▷ Δ[1]) ≫ alongHomotopy H Y = alongHomotopy H X ≫ S ◁ g := rfl

theorem whiskerRight_comp_alongHomotopy {H : S ⊗ Δ[1] ⟶ S} {R : SSet.{u}} {f : R ⟶ S}
    (h : f ▷ Δ[1] ≫ H = fst _ _ ≫ f) (X : SSet.{u}) :
    f ▷ _ ≫ alongHomotopy H X = R ◁ fst _ _ ≫ f ▷ X := by
  ext d ⟨s, x, t⟩
  · exact congrArg (fun φ => φ.app d (s, t)) h
  · rfl

theorem alongHomotopy_comp_whiskerRight {H : S ⊗ Δ[1] ⟶ S} {R : SSet.{u}} {π : S ⟶ R}
    (h : H ≫ π = fst _ _ ≫ π) (X : SSet.{u}) :
    alongHomotopy H X ≫ π ▷ X = π ▷ _ ≫ R ◁ fst _ _ := by
  ext d ⟨s, x, t⟩
  · exact congrArg (fun φ => φ.app d (s, t)) h
  · rfl

theorem whiskerLeft_ι₀_alongHomotopy {H : S ⊗ Δ[1] ⟶ S} {f : S ⟶ S} (h : ι₀ ≫ H = f)
    (X : SSet.{u}) : S ◁ ι₀ ≫ alongHomotopy H X = f ▷ X := by
  subst h
  rfl

theorem whiskerLeft_ι₁_alongHomotopy {H : S ⊗ Δ[1] ⟶ S} {f : S ⟶ S} (h : ι₁ ≫ H = f)
    (X : SSet.{u}) : S ◁ ι₁ ≫ alongHomotopy H X = f ▷ X := by
  subst h
  rfl

/-- The unit: a family is moved along the homotopy. -/
theorem exists_unit_toBimodules {H : S ⊗ Δ[1] ⟶ S} (hH₀ : ι₀ ≫ H = 𝟙 S)
    (hHπ : H ≫ π = fst _ _ ≫ π) (hM : ∀ e ∈ M, (ι₁ ≫ H).app _ e ∈ M) :
    ∃ η : (shapeFamilies p A B π M : SSet.{u}) ⊗ Δ[1] ⟶ shapeFamilies p A B π M,
      shapeMap η = alongHomotopy H _ ≫ shapeMap (𝟙 (shapeFamilies p A B π M : SSet.{u})) ∧
      η ≫ shapeFamilies.proj p A B π M = fst _ _ ≫ shapeFamilies.proj p A B π M := by
  let E : SSet.{u} := shapeFamilies p A B π M
  have hE (e : S _⦋1⦌) (x : E _⦋0⦌) (i : Fin 2) (H' : S ⟶ S) (h : lift (𝟙 S)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = H') :
      (alongHomotopy H E).app _ (e, (E ⊗ Δ[1]).σ 0 (x, stdSimplex.obj₀Equiv.symm i)) =
        (H'.app _ e, E.σ 0 x) := by
    subst h
    exact Prod.ext (congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ => H.app _ (e, t))
      (InfinityCat.const_app_one (stdSimplex.obj₀Equiv.symm i) e).symm) rfl
  refine exists_shapeMap _ _ ?_ (fun v => ?_) ?_
  · rw [Category.assoc, shapeMap_comp, Category.id_comp, tensorHom_def_assoc,
      ← Category.assoc, alongHomotopy_comp_whiskerRight hHπ, Category.assoc, tensorHom_def_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc]
  · let P := endPart π v
    have hr : Subcomplex.range (P.ι ▷ Δ[1] ≫ H) ≤ P := by
      rintro d _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := x.1.2
      exact ⟨y, hy.trans (congrArg (fun φ => φ.app d (x.1.1, x.2)) hHπ).symm⟩
    let H' : (P : SSet.{u}) ⊗ Δ[1] ⟶ P := Subcomplex.lift _ hr
    have hH' : H' ≫ endPart.base π v = fst _ _ ≫ endPart.base π v := by
      rw [endPart.base, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, reassoc_of% hHπ,
        whiskerRight_fst_assoc]
    have h₁ : P.ι ▷ _ ≫ alongHomotopy H E = alongHomotopy H' E ≫ P.ι ▷ E := rfl
    rw [← Category.assoc, h₁, Category.assoc, endPart_shapeMap, Category.id_comp,
      tensorHom_def_assoc, ← Category.assoc, alongHomotopy_comp_whiskerRight hH', Category.assoc,
      tensorHom_def_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  · rintro e he ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun z => IsCoCartesianEdge p ((shapeMap (𝟙 E)).app _ z))
        (hE e x 0 _ hH₀)).mpr (isCoCartesianEdge_shapeMap _ he x)
    · exact (congrArg (fun z => IsCoCartesianEdge p ((shapeMap (𝟙 E)).app _ z))
        (hE e x 1 _ rfl)).mpr (isCoCartesianEdge_shapeMap _ (hM e he) x)

/-- Restriction along a section of the map to the interval is a left inverse of the inclusion of the
bimodules, and the identity maps to the composite in the other order, over the base. -/
theorem exists_transformation_toBimodules
    {f : interval.{u} ⟶ S} (hf : f ≫ π = 𝟙 _) {H : S ⊗ Δ[1] ⟶ S} (hH₀ : ι₀ ≫ H = 𝟙 S)
    (hH₁ : ι₁ ≫ H = π ≫ f) (hHπ : H ≫ π = fst _ _ ≫ π) (hHf : f ▷ Δ[1] ≫ H = fst _ _ ≫ f)
    (hM : ∀ e ∈ M, f.app _ (π.app _ e) ∈ M)
    {j : (shapeFamilies p A B π M : SSet.{u}) ⟶ deltaBimodules p A B}
    (hjp : j ≫ deltaBimodules.proj p A B = shapeFamilies.proj p A B π M)
    (hj : ∀ {T : SSet.{u}} (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})),
      family (g ≫ j) = f ▷ T ≫ shapeMap g)
    {r : (deltaBimodules p A B : SSet.{u}) ⟶ shapeFamilies p A B π M}
    (hrp : r ≫ shapeFamilies.proj p A B π M = deltaBimodules.proj p A B)
    (hr : ∀ {T : SSet.{u}} (g : T ⟶ (deltaBimodules p A B : SSet.{u})),
      shapeMap (g ≫ r) = π ▷ T ≫ family g) :
    r ≫ j = 𝟙 _ ∧ ∃ η : (shapeFamilies p A B π M : SSet.{u}) ⊗ Δ[1] ⟶ shapeFamilies p A B π M,
      ι₀ ≫ η = 𝟙 _ ∧ ι₁ ≫ η = j ≫ r ∧ η ≫ j = fst _ _ ≫ j ∧ r ▷ Δ[1] ≫ η = fst _ _ ≫ r ∧
        η ≫ shapeFamilies.proj p A B π M = fst _ _ ≫ shapeFamilies.proj p A B π M := by
  let E : SSet.{u} := shapeFamilies p A B π M
  let D : SSet.{u} := deltaBimodules p A B
  obtain ⟨η, hη, hηp⟩ := exists_unit_toBimodules (p := p) (A := A) (B := B) hH₀ hHπ
    (fun e he => by rw [hH₁]; exact hM e he)
  have hrj : r ≫ j = 𝟙 D := by
    refine hom_deltaBimodules_ext ?_ (by rw [Category.assoc, hjp, hrp, Category.id_comp])
    have h := hr (𝟙 D)
    rw [Category.id_comp] at h
    rw [hj, h, ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp]
  refine ⟨hrj, η, hom_shapeFamilies_ext ?_ ?_, hom_shapeFamilies_ext ?_ ?_,
    hom_deltaBimodules_ext ?_ ?_, hom_shapeFamilies_ext ?_ ?_, hηp⟩
  · rw [shapeMap_precomp, hη, ← Category.assoc, whiskerLeft_ι₀_alongHomotopy hH₀,
      id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, hηp, ι₀_fst_assoc, Category.id_comp]
  · have h := hj (𝟙 E)
    rw [Category.id_comp] at h
    rw [shapeMap_precomp, hη, ← Category.assoc, whiskerLeft_ι₁_alongHomotopy hH₁,
      comp_whiskerRight_assoc, hr, h]
  · rw [Category.assoc, hηp, ι₁_fst_assoc, Category.assoc, hrp, hjp]
  · rw [hj, hη, ← Category.assoc, whiskerRight_comp_alongHomotopy hHf, hj, Category.assoc,
      whisker_exchange_assoc, ← shapeMap_precomp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, hjp, hηp]
  · have h := hr (𝟙 D)
    rw [Category.id_comp] at h
    rw [shapeMap_precomp, hη, ← Category.assoc, whiskerLeft_alongHomotopy, Category.assoc,
      ← shapeMap_precomp, Category.comp_id, h, ← Category.assoc,
      alongHomotopy_comp_whiskerRight hHπ, hr, Category.assoc, ← family_precomp, Category.comp_id]
  · rw [Category.assoc, hηp, whiskerRight_fst_assoc, Category.assoc]

end Checks.MoritaMapping

end
