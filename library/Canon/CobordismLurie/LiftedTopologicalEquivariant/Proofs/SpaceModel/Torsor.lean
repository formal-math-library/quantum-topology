import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits

/-!
# Torsors of simplicial groups and the singular complex of a principal bundle

Let a simplicial group `G` act freely on a simplicial set `P` and let `p : P ⟶ B` be a map that,
in each dimension, is surjective and whose fibres are the orbits: a torsor over `B`. If `G` is a
Kan complex then `p` is a Kan fibration, as a horn in `P` over a simplex of `B` differs from a
chosen lift of the simplex by a horn in `G`. The extended singular complex of a principal bundle
is a torsor of that of its group.

## Main results

* `CobordismLurie.Torsor.fibration`: the projection of a torsor is a Kan fibration.
* `CobordismLurie.Torsor.fibration_extSing`: so is the singular complex of a principal bundle.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

namespace CobordismLurie.Torsor

section Simplicial

variable {G P B : SSet.{u}} [GrpObj G] [ModObj G P] {p : P ⟶ B}
  (hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : P.obj c), Function.Injective fun g => smulApp G P g x)
  (hfib : ∀ (c : SimplexCategoryᵒᵖ) (x y : P.obj c),
    p.app c x = p.app c y ↔ ∃ g : G.obj c, smulApp G P g x = y)
  (hsurj : ∀ c, Function.Surjective (p.app c))

include hfree hfib hsurj

/-- The projection of a torsor lifts against an inclusion from which maps to the group extend. -/
theorem hasLiftingProperty {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)
    (hA : ∀ f : (A : SSet.{u}) ⟶ G, ∃ g : Δ[n] ⟶ G, A.ι ≫ g = f) :
    HasLiftingProperty A.ι p := by
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hsurj _ (SSet.yonedaEquiv b)
  let x : Δ[n] ⟶ P := SSet.yonedaEquiv.symm x₀
  have hx : x ≫ p = b :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx₀])
  have hd : ∀ (c : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj c),
      ∃! g : G.obj c, smulApp G P g (x.app c s.1) = f.app c s := fun c s => by
    have e : p.app c (x.app c s.1) = p.app c (f.app c s) :=
      (congrArg (fun φ : Δ[n] ⟶ B => φ.app c s.1) hx).trans
        (congrArg (fun φ : (A : SSet.{u}) ⟶ B => φ.app c s) sq.w).symm
    obtain ⟨g, hg⟩ := (hfib c _ _).1 e
    exact ⟨g, hg, fun g' hg' => hfree c _ (hg'.trans hg.symm)⟩
  choose d hd hd' using hd
  obtain ⟨g, hg⟩ := hA
    { app := fun c => ↾d c
      naturality := fun c c' θ => by
        ext s
        refine (hd' c' _ _ ?_).symm
        refine (congrArg (smulApp G P (G.map θ (d c s)))
          (congrArg (fun φ => φ s.1) (x.naturality θ))).trans ?_
        refine ((map_smulApp G P θ (d c s) (x.app c s.1)).symm.trans ?_).trans
          (congrArg (fun φ => φ s) (f.naturality θ)).symm
        exact congrArg (P.map θ) (hd c s) }
  refine ⟨⟨⟨lift g x ≫ ModObj.smul (M := G) (X := P), ?_, ?_⟩⟩⟩
  · ext c s
    exact (congrArg (fun a => smulApp G P a (x.app c s.1))
      (congrArg (fun φ => φ.app c s) hg)).trans (hd c s)
  · ext c s
    refine ((hfib c (x.app c s) _).2 ⟨g.app c s, rfl⟩).symm.trans ?_
    exact congrArg (fun φ : Δ[n] ⟶ B => φ.app c s) hx

/-- **The projection of a torsor of a Kan simplicial group is a Kan fibration.** -/
theorem fibration [SSet.KanComplex G] : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact hasLiftingProperty hfree hfib hsurj _ fun f =>
    exists_extension_of_anodyneExtensions (SSet.anodyneExtensions.horn_ι k) f

end Simplicial

section Bundle

open CobordismLow (extComplex)

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] [ContinuousSMul G P] {π : C(P, X)}
  (h : IsPrincipalBundle G π)

include h

/-- Two simplices of a principal bundle have one image exactly when they lie in one orbit. -/
theorem extSing_map_eq_iff (c : SimplexCategoryᵒᵖ) (x y : (extComplex P).obj c) :
    (extSing.map π).app c x = (extSing.map π).app c y ↔
      ∃ g, smulApp (extComplex G) (extComplex P) g x = y := by
  let a : C(ExtSimplex c.unop.len, P) := x
  let b : C(ExtSimplex c.unop.len, P) := y
  constructor
  · intro e
    obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h a b fun z =>
      congrArg (fun f : C(ExtSimplex c.unop.len, X) => f z) e
    exact ⟨g, ContinuousMap.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact ContinuousMap.ext fun z =>
      (h.map_smul ((show C(ExtSimplex c.unop.len, G) from g) z) (a z)).symm

omit [IsTopologicalGroup G] [ContinuousSMul G P] in
/-- Every simplex of the base of a principal bundle lifts. -/
theorem extSing_map_surjective (c : SimplexCategoryᵒᵖ) :
    Function.Surjective ((extSing.map π).app c) := fun s =>
  let ⟨τ, hτ⟩ := CobordismLow.exists_extSimplex_lift
    (fun b => let ⟨e, he, _⟩ := h b; ⟨e, he⟩) (show C(ExtSimplex c.unop.len, X) from s)
  ⟨τ, ContinuousMap.ext hτ⟩

/-- **The singular complex of a principal bundle is a Kan fibration.** -/
theorem fibration_extSing : Fibration (extSing.map π) :=
  have := extSing.kanComplex (X := G)
  fibration (CobordismLow.smulApp_extSing_injective h) (extSing_map_eq_iff h)
    (extSing_map_surjective h)

end Bundle

end CobordismLurie.Torsor
