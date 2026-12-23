import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The square with one side collapsed

In a Segal space a square with one side degenerate is determined by the two other sides that
end, respectively, begin at the corner opposite to the degenerate one: restriction from the
square with its side at the end `1` of the first factor collapsed to the union of the two sides
is a trivial fibration.

## Main definitions

* `HigherFusion.SplitColimits.squareCollapse`, `squareSides`: the two shapes, with
  `sidesToSquare` between them.

## Main results

* `HigherFusion.SplitColimits.restrictionEquivalences_sidesToSquare`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.SplitColimits

open Canon Canon.SimplicialSpace

/-- The end `v` of the product of the interval with a simplicial set. -/
def prismEnd (K : SSet.{u}) (v : Fin 2) : K ⟶ Δ[1] ⊗ K :=
  lift (SSet.stdSimplex.isTerminalObj₀.from K ≫
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) (𝟙 K)

/-- The square with its side at the final end of the first factor collapsed. -/
abbrev squareCollapse : SSet.{u} :=
  pushout (prismEnd (Δ[1] : SSet.{u}) 1) (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))

/-- The side over the final vertex of the second factor, glued to the side at the initial end of
the first. -/
abbrev squareSides : SSet.{u} :=
  pushout (prismEnd (Δ[0] : SSet.{u}) 0) (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

/-- The two sides in the collapsed square. -/
def sidesToSquare : squareSides.{u} ⟶ squareCollapse :=
  pushout.desc (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ pushout.inl _ _)
    (prismEnd Δ[1] 0 ≫ pushout.inl _ _) (by
      rw [← Category.assoc, ← Category.assoc]
      rfl)

/-- A triangle with its edge from `1` to `2` collapsed. -/
abbrev triangleCollapse : SSet.{u} :=
  pushout (SSet.stdSimplex.{u}.δ (0 : Fin 3))
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))

/-- The triangle with the collapsed edge retracts to the interval. -/
def triangleRetraction : triangleCollapse.{u} ⟶ Δ[1] :=
  pushout.desc (SSet.stdSimplex.σ (1 : Fin 2))
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (by
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))]
      refine (SSet.stdSimplex.map_comp _ _).symm.trans (Eq.trans ?_ (SSet.stdSimplex.map_comp _ _))
      exact congrArg SSet.stdSimplex.map
        (show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide))

/-- The two short edges and the long edge of the triangle are sections of the retraction. -/
theorem retraction_section (i : Fin 3) (hi : i ≠ 0) :
    SSet.stdSimplex.{u}.δ i ≫ pushout.inl _ _ ≫ triangleRetraction = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [triangleRetraction, pushout.inl_desc]
  refine (SSet.stdSimplex.map_comp _ _).symm.trans ?_
  rw [← SSet.stdSimplex.map_id]
  refine congrArg SSet.stdSimplex.map ?_
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · exact (by decide :
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌)
  · exact (by decide :
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌)

/-- The horn onto the interval: the edge from `1` to `2` is collapsed. -/
def hornRetraction : (Λ[2, 1] : SSet.{u}) ⟶ Δ[1] :=
  SSet.horn₂₁.isPushout.desc (𝟙 _)
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (by
      rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp, Category.comp_id]
      refine congrArg SSet.stdSimplex.map ?_
      decide)

/-- The collapsed horn is the interval. -/
theorem isPushout_hornRetraction :
    IsPushout SSet.horn₂₁.ι₁₂ (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      hornRetraction.{u} (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
  refine IsPushout.of_top ?_ (IsPushout.inr_desc _ _ _ _) SSet.horn₂₁.isPushout
  rw [hornRetraction, IsPushout.inl_desc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
  have e : SSet.stdSimplex.{u}.δ (0 : Fin 2) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    congrArg SSet.stdSimplex.map (by decide)
  rw [e]
  exact IsPushout.of_vert_isIso ⟨by simp⟩

variable {Z : SimplicialSpace.{u}} (hF : Z.IsDiscretelyFibrant) (hS : Z.IsSegalSpace)

include hF hS

/-- The long edge of the triangle with collapsed edge restricts invertibly. -/
theorem restrictionEquivalences_longEdge :
    Z.restrictionEquivalences (SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫
      (pushout.inl _ _ : Δ[2] ⟶ triangleCollapse.{u})) := by
  have h₁₂ : (SSet.horn₂₁.ι₁₂ : Δ[1] ⟶ Λ[2, 1]) ≫ (Λ[2, 1] : SSet.Subcomplex Δ[2]).ι =
      SSet.stdSimplex.{u}.δ (0 : Fin 3) := SSet.horn.ι_ι _ _ _
  have h₀₁ : (SSet.horn₂₁.ι₀₁ : Δ[1] ⟶ Λ[2, 1]) ≫ (Λ[2, 1] : SSet.Subcomplex Δ[2]).ι =
      SSet.stdSimplex.{u}.δ (2 : Fin 3) := SSet.horn.ι_ι _ _ _
  let short : (Δ[1] : SSet.{u}) ⟶ triangleCollapse := SSet.stdSimplex.δ 2 ≫ pushout.inl _ _
  have w : hornRetraction.{u} ≫ short = (Λ[2, 1] : SSet.Subcomplex Δ[2]).ι ≫ pushout.inl _ _ := by
    refine SSet.horn₂₁.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hornRetraction, IsPushout.inl_desc, Category.id_comp,
        reassoc_of% h₀₁]
    · rw [← Category.assoc, hornRetraction, IsPushout.inr_desc, reassoc_of% h₁₂, pushout.condition,
        Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      have e : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ SSet.stdSimplex.δ 2 =
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
            SSet.stdSimplex.{u}.δ (0 : Fin 3) :=
        (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
          (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (0 : Fin 3) by decide)).trans
          (SSet.stdSimplex.map_comp _ _))
      rw [reassoc_of% e, pushout.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
            SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  have sq : IsPushout (Λ[2, 1] : SSet.Subcomplex Δ[2]).ι hornRetraction
      (pushout.inl _ _ : Δ[2] ⟶ triangleCollapse.{u}) short := by
    refine IsPushout.of_left ?_ w.symm isPushout_hornRetraction
    rw [h₁₂]
    have e : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ short =
        (pushout.inr _ _ : (Δ[0] : SSet.{u}) ⟶ triangleCollapse) := by
      have := SSet.horn₂₁.ι₁₂ ≫= w
      rw [← Category.assoc, isPushout_hornRetraction.w, Category.assoc, reassoc_of% h₁₂,
        pushout.condition] at this
      have : Epi (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
        (SplitEpi.mk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).epi
      exact (cancel_epi (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))).1 ‹_›
    rw [e]
    exact IsPushout.of_hasPushout _ _
  have hs : Z.restrictionEquivalences short :=
    restrictionEquivalences_of_isPushout sq.flip (restrictionEquivalences_of_innerAnodyne hF hS
      (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)))
  let d : (Δ[1] : SSet.{u}) ⟶ triangleCollapse := SSet.stdSimplex.δ 1 ≫ pushout.inl _ _
  have hd : d ≫ triangleRetraction = 𝟙 _ := by
    simpa only [d, Category.assoc] using retraction_section.{u} 1 (by decide)
  have hsh : short ≫ triangleRetraction = 𝟙 _ := by
    simpa only [short, Category.assoc] using retraction_section.{u} 2 (by decide)
  have : Mono d := mono_of_mono_fac hd
  have hr : ∀ {c : (Δ[1] : SSet.{u}) ⟶ triangleCollapse}, c ≫ triangleRetraction = 𝟙 _ →
      IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap triangleRetraction) Z ≫
        mapSpace.precomp (discreteSpaceMap c) Z) := fun {c} hc => by
    rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp, hc]
    exact (IsWeakEquivalence.of_rlp (restrictionEquivalences_of_isIso Z (𝟙 _)))
  refine (hF.restrictionEquivalences_iff d).2 ((IsWeakEquivalence.comp_iff_right
    ((IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hs)).1 (hr hsh))).1 (hr hd))

/-- **The collapsed square.** A square with collapsed side restricts invertibly to its two other
sides through the opposite corner. -/
theorem restrictionEquivalences_sidesToSquare :
    Z.restrictionEquivalences sidesToSquare.{u} := by
  let low : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
  let up : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
  have hup : SSet.stdSimplex.{u}.δ (0 : Fin 3) ≫ up = prismEnd Δ[1] 1 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [up, prismEnd, Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))]
      refine (SSet.stdSimplex.map_comp _ _).symm.trans (Eq.trans ?_
        (SSet.stdSimplex.map_comp _ _))
      exact congrArg SSet.stdSimplex.map
        (show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)
    · simp only [up, prismEnd, Category.assoc, CartesianMonoidalCategory.lift_snd]
      refine (SSet.stdSimplex.map_comp _ _).symm.trans ?_
      rw [← SSet.stdSimplex.map_id]
      exact congrArg SSet.stdSimplex.map
        (show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by decide)
  let j : triangleCollapse.{u} ⟶ squareCollapse :=
    pushout.desc (up ≫ pushout.inl _ _) (pushout.inr _ _) (by
      rw [reassoc_of% hup, pushout.condition])
  have sqU : IsPushout (pushout.inl _ _ : Δ[2] ⟶ triangleCollapse.{u}) up j (pushout.inl _ _) := by
    refine (IsPushout.of_top ?_ (pushout.inl_desc _ _ _)
      (IsPushout.of_hasPushout (SSet.stdSimplex.{u}.δ (0 : Fin 3))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[1])).flip)
    rw [hup, pushout.inr_desc]
    exact (IsPushout.of_hasPushout _ _).flip
  have sqW : IsPushout (SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫ pushout.inl _ _)
      (SSet.stdSimplex.{u}.δ (1 : Fin 3)) j (low ≫ pushout.inl _ _) :=
    (Canon.SimplicialSpace.isPushout_squareTriangles).flip.paste_horiz sqU
  have hlow : Z.restrictionEquivalences (low ≫ pushout.inl _ _ : Δ[2] ⟶ squareCollapse) :=
    restrictionEquivalences_of_isPushout sqW.flip (restrictionEquivalences_longEdge hF hS)
  -- the two sides are the short edges of the lower triangle
  let b : Arrow.mk ((Λ[2, 1] : SSet.Subcomplex Δ[2]).ι ≫ low ≫
      (pushout.inl _ _ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ squareCollapse.{u})) ≅
      Arrow.mk sidesToSquare.{u} := by
    let e₀ : (Δ[1] : SSet.{u}) ≅ Δ[1] ⊗ Δ[0] :=
      { hom := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
        inv := fst _ _
        hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
    have sqT : IsPushout (SSet.stdSimplex.{u}.δ (0 : Fin 2)) (SSet.stdSimplex.{u}.δ (1 : Fin 2))
        (pushout.inr _ _ : Δ[1] ⟶ squareSides.{u}) (e₀.hom ≫ pushout.inl _ _) := by
      refine (IsPushout.of_hasPushout (prismEnd (Δ[0] : SSet.{u}) 0)
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).flip.of_iso (Iso.refl _)
        (Iso.refl _) e₀.symm (Iso.refl _) ?_ ?_ (by simp)
        ((Category.comp_id _).trans (e₀.inv_hom_id_assoc _).symm)
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        exact congrArg SSet.stdSimplex.map (by decide)
      · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, e₀, prismEnd,
          CartesianMonoidalCategory.lift_fst]
        rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
          Category.id_comp]
        exact congrArg SSet.stdSimplex.map (by decide)
    have hb : (SSet.horn₂₁.isPushout.isoIsPushout _ _ sqT).hom ≫ sidesToSquare.{u} =
        (Λ[2, 1] : SSet.Subcomplex Δ[2]).ι ≫ low ≫ pushout.inl _ _ := by
      refine SSet.horn₂₁.isPushout.hom_ext ?_ ?_
      · rw [IsPushout.inl_isoIsPushout_hom_assoc, sidesToSquare, pushout.inr_desc,
          reassoc_of% (SSet.horn.ι_ι.{u} (1 : Fin 3) 2 (by simp))]
        rw [← Category.assoc]
        refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · simp only [low, prismEnd, Category.assoc, CartesianMonoidalCategory.lift_fst]
          rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))]
          refine (SSet.stdSimplex.map_comp _ _).symm.trans (Eq.trans ?_
            (SSet.stdSimplex.map_comp _ _))
          exact congrArg SSet.stdSimplex.map
            (show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
              SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) by decide)
        · simp only [low, prismEnd, Category.assoc, CartesianMonoidalCategory.lift_snd]
          refine Eq.trans ?_ (SSet.stdSimplex.map_comp _ _)
          rw [← SSet.stdSimplex.map_id]
          exact congrArg SSet.stdSimplex.map
            (show 𝟙 ⦋1⦌ = SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) by decide)
      · rw [IsPushout.inr_isoIsPushout_hom_assoc, sidesToSquare, Category.assoc,
          pushout.inl_desc, reassoc_of% (SSet.horn.ι_ι.{u} (1 : Fin 3) 0 (by simp))]
        simp only [← Category.assoc]
        refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · simp only [low, e₀, Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerLeft_fst]
          rw [← SSet.stdSimplex.map_id]
          refine Eq.trans ?_ (SSet.stdSimplex.map_comp _ _)
          exact congrArg SSet.stdSimplex.map
            (show 𝟙 ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) by decide)
        · simp only [low, e₀, Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc]
          rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))]
          refine (SSet.stdSimplex.map_comp _ _).symm.trans (Eq.trans ?_
            (SSet.stdSimplex.map_comp _ _))
          exact congrArg SSet.stdSimplex.map
            (show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
              SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) by decide)
    exact Arrow.isoMk (SSet.horn₂₁.isPushout.isoIsPushout _ _ sqT) (Iso.refl _)
      (hb.trans (Category.comp_id _).symm)
  exact (restrictionEquivalences_iff_of_arrowIso b).1 (restrictionEquivalences_comp
    (restrictionEquivalences_of_innerAnodyne hF hS
      (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))) hlow)

end HigherFusion.SplitColimits
