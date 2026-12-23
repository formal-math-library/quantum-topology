/-
Maps of the closed-up 3-manifold outside the piece of the source or of the target.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.BordismPresentation.Signature.Model.MappingCylinderMap

/-!
# Outside the piece of an end

A map of the bordism of a representative which is one constant on the face of the source and on
the two sides extends over the closed-up 3-manifold outside the piece of the target, by that
constant, and is there, on the edge of this piece, the map of the closed-up surface of the target
which it gives.  The same holds with source and target exchanged.

## Main results

* `BordismB.CSig.TwoHom.exists_map_off_target`, `exists_map_off_source`.
-/

open scoped Manifold ContDiff
open Set Function Topology Manifold BordismPresentation.Signature

noncomputable section

namespace BordismB.CSig

variable {A B : Obj} {f g : Hom A B} {Y : Type*} [TopologicalSpace Y]

/-- A function which is continuous on the images of continuous maps of compact spaces is
continuous on the closure of what they cover. -/
theorem continuousOn_range_of_comp {P Z : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Z] [T2Space Z] {i : P → Z} (hi : Continuous i) {φ : Z → Y}
    (h : Continuous fun p => φ (i p)) : IsClosed (range i) ∧ ContinuousOn φ (range i) := by
  refine ⟨(isCompact_range hi).isClosed, continuousOn_iff_isClosed.2 fun t ht => ?_⟩
  refine ⟨i '' ((fun p => φ (i p)) ⁻¹' t), ((ht.preimage h).isCompact.image hi).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, p, rfl⟩
    exact ⟨⟨p, hz, rfl⟩, p, rfl⟩
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩
    exact ⟨hp, hz⟩

/-- The boundary inclusion of a closed-up surface is injective. -/
theorem Hom.injective_boundaryIncl (h : Hom A B) : Injective h.boundaryIncl := fun _ _ e =>
  congrArg Prod.snd (h.bounding.injective_targetCollar e)

/-- **Outside the piece of the target.** -/
theorem TwoHom.exists_map_off_target (x : TwoHom f g) (u : C(x.bordism.carrier, Y)) (c : Y)
    (hS : ∀ p, u (x.bordism.sourceCollar (halfLineMk 0, p)) = c)
    (hI : ∀ p, u (x.bordism.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm p)) = c)
    (hO : ∀ p, u (x.bordism.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm p)) = c)
    (v : C(g.closed.carrier, Y)) (vI : ∀ p, v (g.inclIn p) = c) (vO : ∀ p, v (g.inclOut p) = c)
    (vX : ∀ p, v (g.inclBordism p) = u (x.bordism.targetCollar (halfLineMk 0, p))) :
    ∃ G : C(↥(closure (range x.inclTarget)ᶜ), Y), ∀ p hp,
      G ⟨x.inclTarget (g.boundaryIncl p), hp⟩ = v p := by
  classical
  let φT : g.bounding.carrier → Y := Function.extend g.boundaryIncl v fun _ => c
  have hT : ∀ p, φT (g.boundaryIncl p) = v p := fun p => g.injective_boundaryIncl.extend_apply _ _ p
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := x.isClosedUp.exists_map
    (φS := fun _ => c) (φI := fun _ => c) (φX := u) (φO := fun _ => c) (φT := φT)
    ⟨⟨fun _ => rfl, fun p => (hS p).symm, fun _ => rfl⟩,
      ⟨fun p => (hT _).trans (vI p), fun p => (hT _).trans (vX p),
        fun p => (hT _).trans (vO p)⟩,
      fun t y => (hI (t, y)).symm, fun t y => hO (t, y)⟩
  obtain ⟨⟨cS, cI, cX, cO, -⟩, hcov⟩ := x.continuous_incl_and_cover
  obtain ⟨e₁, d₁⟩ := continuousOn_range_of_comp cS (φ := φ) (by simp only [h₁]; fun_prop)
  obtain ⟨e₂, d₂⟩ := continuousOn_range_of_comp cI (φ := φ) (by simp only [h₂]; fun_prop)
  obtain ⟨e₃, d₃⟩ := continuousOn_range_of_comp cX (φ := φ) (by simp only [h₃]; fun_prop)
  obtain ⟨e₄, d₄⟩ := continuousOn_range_of_comp cO (φ := φ) (by simp only [h₄]; fun_prop)
  have hsub : closure (range x.inclTarget)ᶜ ⊆ range x.inclSource ∪ (range x.inclIn ∪
      (range x.inclBordism ∪ range x.inclOut)) :=
    closure_minimal (fun q hq => by
      rcases hcov q with h | h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr h)), absurd h hq]) (e₁.union (e₂.union (e₃.union e₄)))
  exact ⟨⟨fun q => φ q.1, ((d₁.union_of_isClosed (d₂.union_of_isClosed (d₃.union_of_isClosed d₄
    e₃ e₄) e₂ (e₃.union e₄)) e₁ (e₂.union (e₃.union e₄))).mono hsub).domRestrict⟩,
    fun p _ => (h₅ _).trans (hT p)⟩

/-- **Outside the piece of the source.** -/
theorem TwoHom.exists_map_off_source (x : TwoHom f g) (u : C(x.bordism.carrier, Y)) (c : Y)
    (hT : ∀ p, u (x.bordism.targetCollar (halfLineMk 0, p)) = c)
    (hI : ∀ p, u (x.bordism.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm p)) = c)
    (hO : ∀ p, u (x.bordism.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm p)) = c)
    (v : C(f.closed.carrier, Y)) (vI : ∀ p, v (f.inclIn p) = c) (vO : ∀ p, v (f.inclOut p) = c)
    (vX : ∀ p, v (f.inclBordism p) = u (x.bordism.sourceCollar (halfLineMk 0, p))) :
    ∃ G : C(↥(closure (range x.inclSource)ᶜ), Y), ∀ p hp,
      G ⟨x.inclSource (f.boundaryIncl p), hp⟩ = v p := by
  classical
  let φS : f.bounding.carrier → Y := Function.extend f.boundaryIncl v fun _ => c
  have hS : ∀ p, φS (f.boundaryIncl p) = v p := fun p => f.injective_boundaryIncl.extend_apply _ _ p
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := x.isClosedUp.exists_map
    (φS := φS) (φI := fun _ => c) (φX := u) (φO := fun _ => c) (φT := fun _ => c)
    ⟨⟨fun p => (hS _).trans (vI p), fun p => (hS _).trans (vX p),
        fun p => (hS _).trans (vO p)⟩,
      ⟨fun _ => rfl, fun p => (hT p).symm, fun _ => rfl⟩,
      fun t y => (hI (t, y)).symm, fun t y => hO (t, y)⟩
  obtain ⟨⟨-, cI, cX, cO, cT⟩, hcov⟩ := x.continuous_incl_and_cover
  obtain ⟨e₁, d₁⟩ := continuousOn_range_of_comp cT (φ := φ) (by simp only [h₅]; fun_prop)
  obtain ⟨e₂, d₂⟩ := continuousOn_range_of_comp cI (φ := φ) (by simp only [h₂]; fun_prop)
  obtain ⟨e₃, d₃⟩ := continuousOn_range_of_comp cX (φ := φ) (by simp only [h₃]; fun_prop)
  obtain ⟨e₄, d₄⟩ := continuousOn_range_of_comp cO (φ := φ) (by simp only [h₄]; fun_prop)
  have hsub : closure (range x.inclSource)ᶜ ⊆ range x.inclTarget ∪ (range x.inclIn ∪
      (range x.inclBordism ∪ range x.inclOut)) :=
    closure_minimal (fun q hq => by
      rcases hcov q with h | h | h | h | h
      exacts [absurd h hq, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr h)), Or.inl h]) (e₁.union (e₂.union (e₃.union e₄)))
  exact ⟨⟨fun q => φ q.1, ((d₁.union_of_isClosed (d₂.union_of_isClosed (d₃.union_of_isClosed d₄
    e₃ e₄) e₂ (e₃.union e₄)) e₁ (e₂.union (e₃.union e₄))).mono hsub).domRestrict⟩,
    fun p _ => (h₁ _).trans (hS p)⟩

end BordismB.CSig
