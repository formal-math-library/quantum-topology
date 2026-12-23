/-
Cylinders between the mirror image and the dual of a directed line.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Evaluation

/-!
# The mirror image of a directed line
-/

open Set Function Topology Manifold Module Bordism
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

section Mirror

attribute [local instance] HnObject.t2Space HnObject.nonempty finite_time

variable {B : BarData ρ} {Y Z : HnObject.{0} ρ} {f : Y.germ.carrier → Z.germ.carrier}
  {F : Y.germ.hnStructure.bundle.E → Z.germ.hnStructure.bundle.E}

/-- The points of the opposite object correspond to those of the object. -/
def mirrorPoints (hf : Injective f) (hs : Surjective f) (ht : ∀ y, Z.time (f y) = Y.time y) :
    Y.time ⁻¹' {0} ≃ Z.time ⁻¹' {0} :=
  .ofBijective (fun y ↦ ⟨f y, (ht y).trans y.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun z ↦ by
      obtain ⟨y, hy⟩ := hs z
      exact ⟨⟨y, (ht y).symm.trans ((congrArg Z.time hy).trans z.2)⟩, Subtype.ext hy⟩⟩

/-- The points of `Z` and of `Y.dual` are the upper and the lower ends of the cylinder over `Y`. -/
def mirrorEnds (g : Y.time ⁻¹' {0} ≃ Z.time ⁻¹' {0}) :
    (points ![Z]).carrier ⊕ (points ![Y.dual]).carrier ≃ Y.time ⁻¹' {0} ⊕ Y.time ⁻¹' {0} where
  toFun := Sum.elim (fun z ↦ match z with
    | ⟨0, z⟩ => .inr (g.symm z)) fun y ↦ match y with
    | ⟨0, y⟩ => .inl y
  invFun := Sum.elim (fun y ↦ .inr ⟨0, y⟩) fun y ↦ .inl ⟨0, g y⟩
  left_inv := by
    rintro (⟨a, z⟩ | ⟨a, y⟩) <;> fin_cases a
    · exact congrArg (fun z ↦ Sum.inl (Sigma.mk 0 z)) (g.apply_symm_apply z)
    · rfl
  right_inv := by
    rintro (y | y)
    · rfl
    · exact congrArg Sum.inr (g.symm_apply_apply y)

end Mirror

end ComplementaryLemmas.LineBordism
