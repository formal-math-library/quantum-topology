import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.Nerve
import Canon.Lemmas.InfinityCat.HornCollapse
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for locally coCartesian edges

CoCartesian edges are locally coCartesian; for a monomorphism every edge is, so the converse
fails; over a point and for coCartesian fibrations the two notions agree.  Being locally
coCartesian is a property in every base change.  For a functor the locally coCartesian arrows are
the cocartesian arrows of Mathlib, so over a point they are the isomorphisms.
-/

namespace InfinityCat.LocallyCoCartesianEdge.Sanity

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {X S : SSet.{u}}

/-- The edge over `0 ⟶ 1` lies over the edge `e`. -/
theorem edgeOverImage_fst (p : X ⟶ S) (e : X _⦋1⦌) :
    (pullback.fst p _).app _ (edgeOverImage p e) = e := by
  rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- A coCartesian edge is locally coCartesian. -/
theorem isLocallyCoCartesianEdge_of_isCoCartesianEdge {p : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) : IsLocallyCoCartesianEdge p e := by
  intro n σ₀ τ h h0
  obtain ⟨σ, h1, h2⟩ := he n (σ₀ ≫ pullback.fst _ _) (τ ≫ SSet.yonedaEquiv.symm (p.app _ e))
    (by rw [Category.assoc, pullback.condition, reassoc_of% h])
    (by rw [NatTrans.comp_app_apply, h0]; exact edgeOverImage_fst p e)
  refine ⟨pullback.lift σ τ h2, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, h1]
  · rw [Category.assoc, pullback.lift_snd, h]

/-- Every edge is locally coCartesian for a monomorphism. -/
theorem isLocallyCoCartesianEdge_of_mono (p : X ⟶ S) [Mono p] (e : X _⦋1⦌) :
    IsLocallyCoCartesianEdge p e := by
  let q := pullback.snd p (SSet.yonedaEquiv.symm (p.app _ e))
  let s := pullback.lift (f := p) (g := SSet.yonedaEquiv.symm (p.app _ e))
    (SSet.yonedaEquiv.symm e) (𝟙 _) (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])
  intro n σ₀ τ h _
  refine ⟨τ ≫ s, ?_, by rw [Category.assoc, pullback.lift_snd, Category.comp_id]⟩
  rw [← cancel_mono q, Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, h]

/-- The first edge of a horn is locally coCartesian, and it is not coCartesian, for the
inclusion of the horn. -/
theorem isLocallyCoCartesianEdge_horn_ι :
    IsLocallyCoCartesianEdge (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι (hornInitialEdge 0) :=
  isLocallyCoCartesianEdge_of_mono _ _

/-- For a map to a point an edge is locally coCartesian exactly when it is coCartesian. -/
theorem isLocallyCoCartesianEdge_toUnit_iff (p : X ⟶ 𝟙_ SSet.{u}) (e : X _⦋1⦌) :
    IsLocallyCoCartesianEdge p e ↔ IsCoCartesianEdge p e := by
  refine ⟨fun he n σ₀ τ _ h0 => ?_, isLocallyCoCartesianEdge_of_isCoCartesianEdge⟩
  let t : Δ[n + 2] ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.mkHom
    ⟨fun i => if i = 0 then 0 else 1, fun a b hab => by
      dsimp only
      split_ifs with ha hb <;> simp_all⟩)
  let σ₁ := pullback.lift (f := p) (g := SSet.yonedaEquiv.symm (p.app _ e)) σ₀
    ((SSet.horn (n + 2) 0).ι ≫ t) (toUnit_unique _ _)
  have ht : σ₁.app _ (hornInitialEdge n) = edgeOverImage p e := by
    have hq : SSet.yonedaEquiv.symm (σ₁.app _ (hornInitialEdge n)) =
        SSet.yonedaEquiv.symm (edgeOverImage p e) := by
      rw [edgeOverImage, Equiv.symm_apply_apply]
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply,
          pullback.lift_fst, h0]
      · rw [pullback.lift_snd, SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply,
          pullback.lift_snd, Equiv.symm_apply_eq]
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        fin_cases i <;> rfl
    exact SSet.yonedaEquiv.symm.injective hq
  obtain ⟨σ, h1, -⟩ := he n σ₁ t (pullback.lift_snd _ _ _) ht
  refine ⟨σ ≫ pullback.fst _ _, ?_, toUnit_unique _ _⟩
  rw [← Category.assoc, h1, pullback.lift_fst]

/-- The two forms of coCartesian edges in the library agree, so this definition agrees with the
one used for approximations of operads. -/
theorem iff_isLocallyCocartesianEdge (p : X ⟶ S) (e : X _⦋1⦌) :
    IsLocallyCoCartesianEdge p e ↔ SSet.IsLocallyCocartesianEdge p e := by
  constructor
  · intro h n σ τ h0 sq
    obtain ⟨ρ, h1, h2⟩ := h n σ τ sq.w h0
    exact CommSq.HasLift.mk' ⟨ρ, h1, h2⟩
  · intro h n σ τ hw h0
    obtain ⟨ρ⟩ := (h n σ τ h0 ⟨hw⟩).exists_lift
    exact ⟨ρ.l, ρ.fac_left, ρ.fac_right⟩

/-! ### Base change -/

/-- In a pullback square an edge is locally coCartesian exactly when its image is. -/
theorem isLocallyCoCartesianEdge_iff_of_isPullback {X' S' : SSet.{u}} {f : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback f p' p g) (e : X' _⦋1⦌) :
    IsLocallyCoCartesianEdge p' e ↔ IsLocallyCoCartesianEdge p (f.app _ e) :=
  FurtherTheory.LocallyCoCartesian.iff_of_isPullback sq e

/-! ### Locally coCartesian fibrations -/

/-- For a coCartesian fibration the locally coCartesian edges are the coCartesian ones. -/
theorem isLocallyCoCartesianEdge_iff_of_isCoCartesianFibration {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (e : X _⦋1⦌) :
    IsLocallyCoCartesianEdge p e ↔ IsCoCartesianEdge p e :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp e).symm

/-- An inner fibration with enough locally coCartesian edges is a coCartesian fibration exactly
when a composite of two of them is one. -/
theorem isCoCartesianFibration_iff_comp {p : X ⟶ S} (hp : SSet.InnerFibration p)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ IsLocallyCoCartesianEdge p e) :
    IsCoCartesianFibration p ↔
      ∀ t : X _⦋2⦌, IsLocallyCoCartesianEdge p (X.δ 2 t) → IsLocallyCoCartesianEdge p (X.δ 0 t) →
        IsLocallyCoCartesianEdge p (X.δ 1 t) :=
  (FurtherTheory.LocallyCoCartesian.tfae_isCoCartesianFibration hp lift).out 0 1

/-! ### Categories -/

section Categories

variable {E B : Type u} [SmallCategory E] [SmallCategory B]

/-- For a functor the edge of an arrow is locally coCartesian exactly when the arrow is
cocartesian in the sense of Mathlib, which only tests arrows with the same image. -/
theorem isLocallyCoCartesianEdge_nerveMap_iff (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsLocallyCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      P.IsCocartesian (P.map f) f :=
  FurtherTheory.LocallyCoCartesian.nerveMap_iff P f

/-- Over a point these are the isomorphisms. -/
theorem isLocallyCoCartesianEdge_star_iff {x y : E} (f : x ⟶ y) :
    IsLocallyCoCartesianEdge (nerveMap (Functor.star.{u} E)) (ComposableArrows.mk₁ f) ↔
      IsIso f := by
  rw [isLocallyCoCartesianEdge_nerveMap_iff]
  have lift : ∀ {a b : E} (r s : Discrete PUnit.{u + 1}) (g : r ⟶ s) (φ : a ⟶ b),
      (Functor.star.{u} E).IsHomLift g φ := fun r s g φ =>
    IsHomLift.of_fac' _ _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)
  refine ⟨fun h => ?_, fun h => ⟨fun {z} φ _ => ⟨inv f ≫ φ, ⟨lift _ _ _ _, by simp⟩, ?_⟩⟩⟩
  · have := lift _ _ ((Functor.star.{u} E).map f) (𝟙 x)
    obtain ⟨g, ⟨-, hg⟩, -⟩ := h.universal_property (𝟙 x)
    have := lift _ _ ((Functor.star.{u} E).map f) f
    obtain ⟨k, -, hk⟩ := h.universal_property f
    refine ⟨g, hg, (hk (g ≫ f) ⟨lift _ _ _ _, ?_⟩).trans (hk (𝟙 y) ⟨lift _ _ _ _, ?_⟩).symm⟩
    · rw [← Category.assoc, hg, Category.id_comp]
    · exact Category.comp_id f
  · rintro χ ⟨-, hχ⟩
    simp [← hχ]

end Categories

/-- The functor from the category `b ← a → c` to the chain `0 → 1 → 2`. -/
def spanToChain : WalkingSpan ⥤ Fin 3 :=
  span (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (0 : Fin 3) ≤ 2))

/-- An inner fibration with a locally coCartesian edge that is not coCartesian: the functor from
`b ← a → c` to `0 → 1 → 2`, where `a → c` does not factor through `a → b`. -/
theorem isLocallyCoCartesianEdge_span :
    IsLocallyCoCartesianEdge (nerveMap spanToChain) (ComposableArrows.mk₁ WalkingSpan.Hom.fst) ∧
      ¬ IsCoCartesianEdge (nerveMap spanToChain)
        (ComposableArrows.mk₁ WalkingSpan.Hom.fst) := by
  rw [isLocallyCoCartesianEdge_nerveMap_iff, isCoCartesianEdge_nerveMap_mk₁_iff]
  constructor
  · refine ⟨fun {z} φ hφ => ?_⟩
    have hz : spanToChain.obj z = (1 : Fin 3) := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hφ
    obtain rfl : z = WalkingSpan.left := by
      rcases z with _ | _ | _
      · exact absurd hz (by decide)
      · rfl
      · exact absurd hz (by decide)
    exact ⟨𝟙 _, ⟨inferInstance, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  · intro h
    obtain ⟨g, -⟩ := h WalkingSpan.Hom.snd (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      (Subsingleton.elim _ _)
    cases g

/-- The first edge of the horn is not locally coCartesian for the collapse of the horn onto the
interval: its second edge lies over the same edge and does not factor through it. -/
theorem not_isLocallyCoCartesianEdge_collapse :
    ¬ IsLocallyCoCartesianEdge hornCollapse.{u} (hornFirstEdge.app _ (SSet.yonedaEquiv (𝟙 _))) :=
  not_isLocallyCoCartesianEdge_hornCollapse

end InfinityCat.LocallyCoCartesianEdge.Sanity
