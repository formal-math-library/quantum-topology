import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.Radial
import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.Suspension

/-!
# The morphisms of a transitive representation

For a compact group `G` that is transitive on the unit sphere of `V`, with `H` the stabilizer of
`v` and `L` its orthogonal complement: the morphisms
`F_{G,V} ⟶ Σ^∞_+ L_{G,V} ⟶ F_{H,L} ⟶ sh F_{G,V}`.
-/

open CategoryTheory MonoidalCategory Topology OrthogonalEmbeddingSpace
open scoped OnePoint

universe u

noncomputable section

namespace ComplementaryLemmas

/-- A morphism `F_{G,V} ⟶ X` is determined by its value at the class of `Id_V`. -/
theorem semifreeLevel_hom_ext {V : LinearIsometryEquivCat.{u}} {G : Type*} [Group G]
    {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} {X : CoordinateFreeOrthogonalSpectrum.{u}}
    {φ ψ : semifreeLevelSpectrum ρ ⟶ X}
    (h : φ.f V (SemifreeLevel.unit ρ) = ψ.f V (SemifreeLevel.unit ρ)) : φ = ψ := by
  have hf : φ.f = ψ.f := by
    funext W y
    obtain ⟨y⟩ := y
    have e : (Quot.mk _ y : SemifreeLevel W.carrier ρ) = (SemifreeLevel.unit ρ).act y :=
      (SemifreeLevel.unit_act y).symm
    rw [e]
    exact (φ.f_act V W (SemifreeLevel.unit ρ) y).trans
      ((congrArg (fun z => X.act V W z y) h).trans (ψ.f_act V W (SemifreeLevel.unit ρ) y).symm)
  cases φ
  cases ψ
  congr

variable {G : Type} [Group G] [TopologicalSpace G] {V : GInnerProductSpace.{0, 0} G}
  {v : Metric.sphere (0 : V) 1}

section Radial

variable (ht : ∀ w : V, ‖w‖ = 1 → ∃ g, V.act g v = w)

include ht in
/-- Every vector is `g t v` for some `g` and `t ≥ 0`. -/
theorem exists_eq_act_smul (w : V) : ∃ g, ∃ t : ℝ, 0 ≤ t ∧ w = V.act g (t • (v : V)) := by
  by_cases h0 : w = 0
  · exact ⟨1, 0, le_rfl, by rw [zero_smul, map_zero, h0]⟩
  · obtain ⟨g, hg⟩ := ht (‖w‖⁻¹ • w)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
    refine ⟨g, ‖w‖, norm_nonneg w, ?_⟩
    rw [map_smul, hg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

/-- The radial map commutes with the actions of `G`. -/
theorem radialMap_equivariant (g : G) (x : OnePoint V) :
    (semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act).act ⟨V⟩ ⟨V⟩
      (radialMap ht x) (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
        (show (⟨V⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨V⟩ from V.act g)) =
      radialMap ht (OnePoint.map (V.act g) x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    obtain ⟨a, t, ht0, rfl⟩ := exists_eq_act_smul ht w
    rcases ht0.eq_or_lt with rfl | h
    · rw [OnePoint.map_some, zero_smul, map_zero, map_zero, radialMap_zero]
      rfl
    · rw [OnePoint.map_some, radialMap_smul ht a h, ← Function.comp_apply (f := V.act g),
        ← LinearIsometryEquiv.coe_mul, ← map_mul, radialMap_smul ht (g * a) h]
      refine congrArg (fun z => Quot.mk _ (OnePoint.some z)) (Subtype.ext (Prod.ext ?_ ?_))
      · refine ContinuousLinearMap.ext fun x => ?_
        change V.act g (V.act a x) = V.act (g * a) x
        rw [map_mul]
        rfl
      · change V.act g (((t ^ 2 - 1) / t) • V.act a v) + 0 = ((t ^ 2 - 1) / t) • V.act (g * a) v
        rw [add_zero, map_smul, map_mul]
        rfl

/-- The morphism `T : Σ^∞_+ L_{G,V} ⟶ F_{H,L}`, adjoint to the radial map. -/
def radialMorphism [CompactSpace G] : embeddingSuspension (V := ⟨V⟩) V.act ⟶
    semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act :=
  suspensionLift _ ⟨radialMap ht, continuous_radialMap ht⟩ rfl (radialMap_equivariant ht)

theorem radialMorphism_suspensionPoint [CompactSpace G] (x : OnePoint V) :
    (radialMorphism ht).f ⟨V⟩ (suspensionPoint V.act x) = radialMap ht x :=
  suspensionLift_suspensionPoint (V := ⟨V⟩) (ρ := V.act) _ _ rfl (radialMap_equivariant ht) x

end Radial

/-- `ψ⁻¹·G` is fixed by `H`. -/
theorem psiPoint_fixed (h : stabilizer V v) :
    (shift ⟨ℝ⟩ (semifreeLevelSpectrum (V := ⟨V⟩) V.act)).act ⟨complement V v⟩ ⟨complement V v⟩
      (psiPoint v) (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
        (show (⟨complement V v⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨complement V v⟩ from
          (complementRep V v).act h)) = psiPoint v := by
  refine (Quot.sound ⟨(h : G), congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))⟩).symm
  · refine ContinuousLinearMap.ext fun x => (psi V v).injective ?_
    change V.act h (x - inner ℝ (v : V) x • (v : V)) + inner ℝ (v : V) x • (v : V) =
      psi V v ((psi V v).symm (V.act h x))
    rw [map_sub, map_smul, h.2, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
  · exact (add_zero _).trans (map_zero _)

/-- The morphism `i : F_{H,L} ⟶ sh F_{G,V}`, adjoint to `ψ⁻¹·G`. -/
def psiMorphism : semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act ⟶
    shift ⟨ℝ⟩ (semifreeLevelSpectrum (V := ⟨V⟩) V.act) :=
  SemifreeLevel.liftHom (V := ⟨complement V v⟩) _ (psiPoint v) psiPoint_fixed

/-- `0 ∧ Id·G` is fixed by `G`. -/
theorem suspensionPoint_zero_fixed (g : G) :
    (embeddingSuspension (V := ⟨V⟩) V.act).act ⟨V⟩ ⟨V⟩ (suspensionPoint V.act (0 : V))
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
        (show (⟨V⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨V⟩ from V.act g)) =
      suspensionPoint V.act (0 : V) := by
  refine (Quot.sound ⟨g, congrArg OnePoint.some (Prod.ext (Subtype.ext ?_) ?_)⟩).symm
  · exact ContinuousLinearMap.ext fun _ => rfl
  · exact (add_zero _).trans (map_zero _)

/-- The morphism `a : F_{G,V} ⟶ Σ^∞_+ L_{G,V}`, adjoint to `0 ∧ Id·G`. -/
def zeroMorphism : semifreeLevelSpectrum (V := ⟨V⟩) V.act ⟶ embeddingSuspension (V := ⟨V⟩) V.act :=
  SemifreeLevel.liftHom (V := ⟨V⟩) _ (suspensionPoint V.act (0 : V)) suspensionPoint_zero_fixed

end ComplementaryLemmas
