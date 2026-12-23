import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension

/-!
# Restriction between cotensors

A map of simplicial sets `J' ⟶ J` restricts the `J`-shaped diagrams of an object of a simplicial
category to `J'`-shaped ones.  If `J` consists of two arrows glued at an end, its diagrams are pairs
of arrows that agree there.

## Main results

* `ComplementaryLemmas.CosmosLink.bijective_toCotensor`: the morphisms to a cotensor.
* `ComplementaryLemmas.CosmosLink.isPullback_restrictArrows`: the cotensor with two arrows glued at an end
  is a pullback of two objects of arrows, in each functor space.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory SSet
open InfinityCat (arrowEnd)

noncomputable section

namespace ComplementaryLemmas.CosmosLink

/-- The maps out of a point are the vertices. -/
def mapsFromPointIso (Q : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj Q ≅ Q where
  hom := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev _).app Q
  inv := MonoidalClosed.curry (snd _ _)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    have h : snd Δ[0] _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        𝟙 (Δ[0] ⊗ (ihom (Δ[0] : SSet.{v})).obj Q) :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      reassoc_of% h, MonoidalClosed.uncurry_id_eq_ev]
  inv_hom_id := by
    have h : MonoidalClosed.curry (snd Δ[0] Q) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Q) ≫
            (Δ[0] : SSet.{v}) ◁ MonoidalClosed.curry (snd Δ[0] Q) := by
      rw [lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp, comp_const]
    rw [reassoc_of% h, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]

section Pullbacks

variable {E M N Q S : SSet.{v}} {r : E ⟶ M} {l : E ⟶ N} {c : M ⟶ Q} {c' : N ⟶ Q}

/-- A pullback square stays one if a second map out of one corner is recorded in two others. -/
theorem isPullback_lift_right (sq : IsPullback r l c c') (d : M ⟶ S) :
    IsPullback r (lift l (r ≫ d)) (lift c d) (c' ⊗ₘ 𝟙 S) :=
  ⟨⟨by simp [sq.w]⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => sq.lift s.fst (s.snd ≫ fst N S)
      (by simpa using congrArg (· ≫ fst Q S) s.condition))
    (fun s => sq.lift_fst _ _ _)
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simpa using congrArg (· ≫ snd Q S) s.condition))
    (fun s m h₁ h₂ => sq.hom_ext (by simp [h₁]) (by simp [← h₂]))⟩⟩

/-- A pullback square stays one if a second map out of one corner is recorded in two others. -/
theorem isPullback_lift_left (sq : IsPullback r l c c') (d : M ⟶ S) :
    IsPullback r (lift (r ≫ d) l) (lift d c) (𝟙 S ⊗ₘ c') :=
  ⟨⟨by simp [sq.w]⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => sq.lift s.fst (s.snd ≫ snd S N)
      (by simpa using congrArg (· ≫ snd S Q) s.condition))
    (fun s => sq.lift_fst _ _ _)
    (fun s => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using congrArg (· ≫ fst S Q) s.condition) (by simp))
    (fun s m h₁ h₂ => sq.hom_ext (by simp [h₁]) (by simp [← h₂]))⟩⟩

end Pullbacks

/-- Restriction to a vertex of the interval is evaluation there. -/
theorem pre_mapsFromPointIso (Q : SSet.{v}) (f : Δ[0] ⟶ (Δ[1] : SSet.{v})) (k : Fin 2)
    (h : f.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm k) :
    (MonoidalClosed.pre f).app Q ≫ (mapsFromPointIso Q).hom = arrowEnd Q k := by
  have e : (MonoidalClosed.pre f).app Q ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (Δ[0] : SSet.{v}) ◁ (MonoidalClosed.pre f).app Q := by
    rw [lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp, comp_const]
  rw [mapsFromPointIso, reassoc_of% e, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    lift_whiskerRight_assoc, const_comp, h, arrowEnd]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition takes a morphism in the middle from one side to the other. -/
theorem postcomp_eComp (X : C) {Y Y' : C} (g : Y ⟶ Y') (Z : C) :
    eHomWhiskerLeft SSet X g ▷ sHom Y' Z ≫ eComp SSet X Y' Z =
      sHom X Y ◁ eHomWhiskerRight SSet g Z ≫ eComp SSet X Y Z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp_assoc, whisker_assoc_symm,
    triangle_assoc_comp_left_inv_assoc, e_assoc', Category.assoc]
  simp

variable {A : C} {J J' : SSet.{v}}

/-- The point of the mapping object that a morphism to a cotensor is sent to. -/
theorem eHomEquiv_comparison (T : Cotensor J A) {X : C} (x : X ⟶ T.obj) :
    eHomEquiv SSet x ≫ cotensorComparison SSet T.counit X =
      MonoidalClosed.curry ((ρ_ J).hom ≫ T.counit ≫ eHomWhiskerRight SSet x A) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, cotensorComparison, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]
  simp

/-- **The universal property of a cotensor**: a morphism to it is a diagram in the functor space. -/
theorem bijective_toCotensor (T : Cotensor J A) (X : C) :
    Function.Bijective fun x : X ⟶ T.obj => T.counit ≫ eHomWhiskerRight SSet x A := by
  have := T.isIso_comparison X
  refine ⟨fun x y h => (eHomEquiv SSet).injective
    ((cancel_mono (cotensorComparison SSet T.counit X)).1 ?_), fun m => ?_⟩
  · rw [eHomEquiv_comparison, eHomEquiv_comparison]
    exact congrArg (fun t => MonoidalClosed.curry ((ρ_ J).hom ≫ t)) h
  · refine ⟨(eHomEquiv SSet).symm (MonoidalClosed.curry ((ρ_ J).hom ≫ m) ≫
      inv (cotensorComparison SSet T.counit X)),
      (cancel_epi (ρ_ J).hom).1 (MonoidalClosed.curry_injective ?_)⟩
    rw [← eHomEquiv_comparison, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]

/-- Restriction of diagrams is restriction in the functor spaces. -/
theorem comparison_restrict (T : Cotensor J A) (T' : Cotensor J' A) (i : J' ⟶ J)
    (r : T.obj ⟶ T'.obj)
    (hr : T'.counit ≫ eHomWhiskerRight SSet r A = i ≫ T.counit) (X : C) :
    eHomWhiskerLeft SSet X r ≫ cotensorComparison SSet T'.counit X =
      cotensorComparison SSet T.counit X ≫ (MonoidalClosed.pre i).app _ := by
  apply MonoidalClosed.uncurry_injective
  rw [InfinityCat.uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, cotensorComparison,
    cotensorComparison, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← hr, MonoidalCategory.whiskerLeft_comp_assoc,
    ← postcomp_eComp, whisker_exchange_assoc]

/-- The restrictions of a cotensor with two arrows glued at an end to the arrows form a pullback
square of functor spaces. -/
theorem isPullback_restrictArrows (T : Cotensor J A) (P : Cotensor (Δ[1] : SSet.{v}) A)
    {f : Δ[0] ⟶ (Δ[1] : SSet.{v})} {i j : Δ[1] ⟶ J} (sq : IsPushout f f i j) {l r : T.obj ⟶ P.obj}
    (hl : P.counit ≫ eHomWhiskerRight SSet l A = i ≫ T.counit)
    (hr : P.counit ≫ eHomWhiskerRight SSet r A = j ≫ T.counit) (X : C) {d : P.obj ⟶ A}
    {k : Fin 2} (hf : f.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm k)
    (hd : cotensorComparison SSet P.counit X ≫ arrowEnd _ k = eHomWhiskerLeft SSet X d) :
    IsPullback (eHomWhiskerLeft SSet X r) (eHomWhiskerLeft SSet X l) (eHomWhiskerLeft SSet X d)
      (eHomWhiskerLeft SSet X d) := by
  have := T.isIso_comparison X
  have := P.isIso_comparison X
  have ends : (MonoidalClosed.pre f).app _ ≫ (mapsFromPointIso _).hom =
      inv (cotensorComparison SSet P.counit X) ≫ eHomWhiskerLeft SSet X d := by
    rw [pre_mapsFromPointIso _ f k hf, ← hd, IsIso.inv_hom_id_assoc]
  have side {i : Δ[1] ⟶ J} {r : T.obj ⟶ P.obj}
      (h : P.counit ≫ eHomWhiskerRight SSet r A = i ≫ T.counit) :
      (MonoidalClosed.pre i).app _ ≫ inv (cotensorComparison SSet P.counit X) =
        inv (cotensorComparison SSet T.counit X) ≫ eHomWhiskerLeft SSet X r := by
    rw [IsIso.comp_inv_eq, Category.assoc, comparison_restrict T P i r h, IsIso.inv_hom_id_assoc]
  exact (InfinityCat.isPullback_pre sq).of_iso (asIso (cotensorComparison SSet T.counit X)).symm
    (asIso (cotensorComparison SSet P.counit X)).symm
    (asIso (cotensorComparison SSet P.counit X)).symm (mapsFromPointIso _) (side hr) (side hl)
    ends ends

end ComplementaryLemmas.CosmosLink

end
