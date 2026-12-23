import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.CobordismProgram.StrictLifts.Deformation

/-!
# Lifts of the Gauss map and bundle maps form homotopy equivalent spaces

Let `θ : X → BO(d)` have the homotopy lifting property.  The simplicial set of the smooth families
of `d`-manifolds with lifts of their Gauss maps through `θ` is a part of that of the families with
bundle maps to `θ*γ_d`, and the inclusion is a homotopy equivalence.

## Main results

* `CobordismProgram.StrictLifts.exists_homotopyInverse`
-/

open Bundle CategoryTheory HigherBord MonoidalCategory Simplicial TopCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

variable {l m d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- The coordinate of the end of the interval, along a simplex of the interval. -/
def time (g : Fin (l + 1) → Fin 2) (s : ExtSimplex l) : I :=
  Set.projIcc 0 1 zero_le_one ((ExtSimplex.map g s).1 1)

/-- The coordinate is continuous. -/
theorem continuous_time (g : Fin (l + 1) → Fin 2) : Continuous (time g) :=
  continuous_projIcc.comp ((continuous_apply 1).comp
    (continuous_subtype_val.comp (ExtSimplex.continuous_map g)))

/-- The coordinate along a simplex that factors through another one. -/
theorem time_comp (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin 2) (s : ExtSimplex m) :
    time (g ∘ f) s = time g (ExtSimplex.map f s) := by
  rw [time, ExtSimplex.map_comp, time]

/-- The coordinate vanishes at the start of the interval. -/
theorem time_zero : time (fun _ : Fin (l + 1) ↦ 0) = fun _ ↦ 0 := funext fun s ↦ by
  simp [time, ExtSimplex.map, ExtSimplex.pushforward_apply]

/-- The coordinate is one at the end of the interval. -/
theorem time_one : time (fun _ : Fin (l + 1) ↦ 1) = fun _ ↦ 1 := funext fun s ↦ by
  simp [time, ExtSimplex.map, ExtSimplex.pushforward_apply, s.2]

variable (Λ : PathLifting θ) (k : ℕ)

/-- The bundle maps deformed to lifts of the Gauss map. -/
def toLifts : families (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k ⟶ (lifts θ k : SSet) where
  app L := TypeCat.ofHom fun G ↦ ⟨⟨deform Λ (fun _ ↦ 1) (fun _ ↦ 1) G.1,
    isStructuredFamily_deform Λ continuous_const continuous_const G.2 (.inl fun _ ↦ one_ne_zero)⟩,
    isLift_deform_one (Λ := Λ) (c := fun _ ↦ 1) (G := G.1)⟩
  naturality _ _ f := by
    ext G : 3
    exact Subtype.ext (Subtype.ext (Set.ext fun z ↦ Iff.rfl))

/-- The deformation of the bundle maps, along the simplices of the interval. -/
def familiesHomotopy : SSet.Homotopy (𝟙 (families _ (TangentialFibre θ) d k))
    (toLifts Λ k ≫ (lifts θ k).ι) where
  h :=
    { app := fun L ↦ TypeCat.ofHom fun x ↦
        ⟨deform Λ (fun _ ↦ 1) (time (SSet.stdSimplex.objEquiv x.2).toOrderHom) x.1.1,
          isStructuredFamily_deform Λ continuous_const (continuous_time _) x.1.2
            (.inl fun _ ↦ one_ne_zero)⟩
      naturality := fun L L' f ↦ by
        ext x : 3
        refine Subtype.ext ?_
        change deform Λ (fun _ ↦ 1) (time ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘
          f.unop.toOrderHom)) (GraphInf.map f.unop.toOrderHom ⁻¹' x.1.1) =
            GraphInf.map f.unop.toOrderHom ⁻¹' deform Λ (fun _ ↦ 1)
              (time (SSet.stdSimplex.objEquiv x.2).toOrderHom) x.1.1
        rw [preimage_deform, funext (time_comp _ _)]
        rfl }
  h₀ := by
    ext L G : 4
    exact Subtype.ext ((congrArg (deform Λ (fun _ ↦ 1) · G.1) time_zero).trans
      (deform_zero continuous_const G.2 (.inl fun _ ↦ one_ne_zero)))
  h₁ := by
    ext L G : 4
    exact Subtype.ext (congrArg (deform Λ (fun _ ↦ 1) · G.1) time_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The function on the interval that falls from one to zero in the first half. -/
def early (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (1 - 2 * t)

/-- The function on the interval that falls from one to zero in the second half. -/
def late (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (2 - 2 * t)

/-- The function that falls in the first half is continuous. -/
theorem continuous_early : Continuous early :=
  continuous_projIcc.comp (by fun_prop)

/-- The function that falls in the second half is continuous. -/
theorem continuous_late : Continuous late :=
  continuous_projIcc.comp (by fun_prop)

/-- At each time the first function vanishes or the second one is zero or one. -/
theorem early_mul_late (t : I) : (early t : ℝ) * (late t * (1 - late t)) = 0 := by
  rcases le_total (2 * t : ℝ) 1 with h | h
  · rw [late, Set.projIcc_of_right_le _ (by linarith)]
    simp
  · rw [early, Set.projIcc_of_le_left _ (by linarith)]
    simp

/-- The deformation of the lifts of the Gauss map.  First the paths of planes become constant, then
their lifts become shorter. -/
def liftsHomotopy : SSet.Homotopy ((lifts θ k).ι ≫ toLifts Λ k) (𝟙 (lifts θ k : SSet)) where
  h :=
    { app := fun L ↦ TypeCat.ofHom fun x ↦
        ⟨⟨deform Λ (early ∘ time (SSet.stdSimplex.objEquiv x.2).toOrderHom)
            (late ∘ time (SSet.stdSimplex.objEquiv x.2).toOrderHom) x.1.1.1,
          isStructuredFamily_deform Λ (continuous_early.comp (continuous_time _))
            (continuous_late.comp (continuous_time _)) x.1.1.2 (.inr x.1.2)⟩,
            IsLift.deform x.1.2 fun s ↦ early_mul_late _⟩
      naturality := fun L L' f ↦ by
        ext x : 3
        refine Subtype.ext (Subtype.ext ?_)
        change deform Λ (early ∘ time ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘
          f.unop.toOrderHom)) (late ∘ time ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘
            f.unop.toOrderHom)) (GraphInf.map f.unop.toOrderHom ⁻¹' x.1.1.1) =
              GraphInf.map f.unop.toOrderHom ⁻¹' deform Λ
                (early ∘ time (SSet.stdSimplex.objEquiv x.2).toOrderHom)
                  (late ∘ time (SSet.stdSimplex.objEquiv x.2).toOrderHom) x.1.1.1
        rw [preimage_deform, funext (time_comp _ _)]
        rfl }
  h₀ := by
    ext L G : 4
    have h₁ : early ∘ (fun _ : ExtSimplex L.unop.len ↦ (0 : I)) = fun _ ↦ 1 := funext fun _ ↦ by
      simp [early]
    have h₂ : late ∘ (fun _ : ExtSimplex L.unop.len ↦ (0 : I)) = fun _ ↦ 1 := funext fun _ ↦
      Set.projIcc_of_right_le zero_le_one (by simp)
    refine Subtype.ext (Subtype.ext ?_)
    change deform Λ (early ∘ time fun _ ↦ 0) (late ∘ time fun _ ↦ 0) G.1.1 =
      deform Λ (fun _ ↦ 1) (fun _ ↦ 1) G.1.1
    rw [time_zero, h₁, h₂]
  h₁ := by
    ext L G : 4
    have h₁ : late ∘ (fun _ : ExtSimplex L.unop.len ↦ (1 : I)) = fun _ ↦ 0 := funext fun _ ↦ by
      simp [late]
    refine Subtype.ext (Subtype.ext ?_)
    change deform Λ (early ∘ time fun _ ↦ 1) (late ∘ time fun _ ↦ 1) G.1.1 = G.1.1
    rw [time_one, h₁]
    exact deform_zero continuous_const G.1.2 (.inr G.2)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

omit Λ k in
/-- A map with the homotopy lifting property has continuous lifts of paths. -/
theorem nonempty_pathLifting (hθ : ∀ (Y : Type) [TopologicalSpace Y] (f : C(Y, X))
    (H : C(Y × I, infiniteGrassmannian d)), (∀ y, H (y, 0) = θ (f y)) →
      ∃ K : C(Y × I, X), (∀ y, K (y, 0) = f y) ∧ ∀ p, θ (K p) = H p) :
    Nonempty (PathLifting θ) := by
  obtain ⟨K, hK₀, hK⟩ := hθ {y : X × C(I, infiniteGrassmannian d) // y.2 0 = θ y.1}
    ⟨fun y ↦ y.1.1, by fun_prop⟩ ⟨fun p ↦ p.1.1.2 p.2, by fun_prop⟩ fun y ↦ y.2
  exact ⟨⟨K, hK₀, fun y t ↦ hK (y, t)⟩⟩

omit Λ in
/-- **Lifts of the Gauss map and bundle maps form homotopy equivalent spaces.**  For a map `θ` with
the homotopy lifting property, the inclusion of the smooth families with lifts of their Gauss maps
through `θ` into those with bundle maps to `θ*γ_d` has a homotopy inverse. -/
theorem exists_homotopyInverse (hθ : ∀ (Y : Type) [TopologicalSpace Y] (f : C(Y, X))
    (H : C(Y × I, infiniteGrassmannian d)), (∀ y, H (y, 0) = θ (f y)) →
      ∃ K : C(Y × I, X), (∀ y, K (y, 0) = f y) ∧ ∀ p, θ (K p) = H p) :
    ∃ r : families _ (TangentialFibre θ) d k ⟶ (lifts θ k : SSet),
      Nonempty (SSet.Homotopy ((lifts θ k).ι ≫ r) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (𝟙 _) (r ≫ (lifts θ k).ι)) := by
  obtain ⟨Λ⟩ := nonempty_pathLifting hθ
  exact ⟨toLifts Λ k, ⟨liftsHomotopy Λ k⟩, ⟨familiesHomotopy Λ k⟩⟩

end CobordismProgram.StrictLifts
