/-
The Chern–Simons lines of the trivial group with the zero cochain.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.TrivialFields

/-!
# Lines of the trivial group

With the zero cochain every phase is one, so that the sections of a line are the constant
functions and the line is `ℂ`.
-/

noncomputable section

namespace ChernSimons.TrivialGroup

open Bundle MulOpposite ChernSimons.UniversalData
open scoped Manifold ContDiff

attribute [local instance] charts lieGroup

variable [MulAction Unit Unit]

/-- With the zero cochain every phase is one. -/
theorem cochainPhase_data_zero (C : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) :
    (data 0).cochainPhase C = 1 := by
  have h : edgeCochain 0 C = 0 := by simp [edgeCochain, Finsupp.linearCombination_apply]
  show ((AddCircle.toCircle ((edgeCochain 0 C : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = 1
  rw [h]
  simp

/-- With the zero cochain a section of a line is constant. -/
theorem line_apply_eq_apply (S : SurfaceField (𝓡 0) Unit) (s :
    (data 0).line S.surface.orientation S.connection)
    (F F' : PrincipalBundle.connectionMaps (data 0).connection S.connection)
    (y y' : Manifold.SmoothFundamentalCycle S.surface.orientation 2) :
    s.1 F' y' = s.1 F y := by
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := (data 0).exists_path S.isConnection F F'
  obtain ⟨w, hw⟩ := y.exists_chainBoundary_eq_sub y'
  rw [(data 0).line_apply_eq s.2 hK h0 h1 hk hkK hw]
  simp only [UniversalData.cylinderPhase, UniversalData.productPhase]
  rw [cochainPhase_data_zero, cochainPhase_data_zero, one_mul, one_mul]

/-- With the zero cochain the constants are sections. -/
theorem const_mem_lineOf (S : SurfaceField (𝓡 0) Unit) (c : ℂ) :
    (fun _ _ => c) ∈ (data 0).line S.surface.orientation S.connection := by
  refine ⟨fun y F₀ F₁ K _ _ _ k hk _ => ?_, fun F y y' w _ f hf _ => ?_⟩
  · show c = _
    simp only [UniversalData.cylinderPhase, UniversalData.productPhase]
    rw [cochainPhase_data_zero, one_mul]
  · show c = _
    rw [cochainPhase_data_zero, one_mul]

/-- The line of the zero cochain is `ℂ`, by the value of a section. -/
def lineEquiv (S : SurfaceField (𝓡 0) Unit) : ℂ ≃ₗ[ℂ]
    (data 0).line S.surface.orientation S.connection :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨fun _ _ => c, const_mem_lineOf S c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      obtain ⟨F₀⟩ := ((data 0).connectionMaps_nonempty S.isConnection).to_subtype
      obtain ⟨y₀⟩ :=
        Manifold.SmoothFundamentalCycle.nonempty_surface S.surface.orientation
      exact ⟨fun a b h => congrFun (congrFun (congrArg Subtype.val h) F₀) y₀,
        fun s => ⟨s.1 F₀ y₀, Subtype.ext (funext fun F => funext fun y =>
          (line_apply_eq_apply S s F₀ F y₀ y).symm)⟩⟩)

end ChernSimons.TrivialGroup
