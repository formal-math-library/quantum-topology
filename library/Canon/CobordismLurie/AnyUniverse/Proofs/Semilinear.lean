import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Equivariant maps along a semilinear map with unique translates

Restriction of equivariant maps along a semilinear map is bijective when every simplex of the
target is a translate of an image and the translate is unique up to the source group.

## Main results

* `CobordismLurie.isIso_restrictAlong_of_translates`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismGeneral

namespace CobordismLurie

variable {H G P L Y : SSet.{w}} [GrpObj H] [GrpObj G] [ModObj H P] [ModObj G L]
  [ModObj H Y] [ModObj G Y] {φ : H ⟶ G}

/-- Restriction along a semilinear map is an isomorphism on equivariant maps when every simplex of
the target is a translate of an image, in a way unique up to the source group. -/
theorem isIso_restrictAlong_of_translates (q : P ⟶ L) (hq : IsSemilinear φ q)
    (hY : IsSemilinear φ (𝟙 Y))
    (hsurj : ∀ c (β : L.obj c), ∃ (g : G.obj c) (p : P.obj c), smulApp G L g (q.app c p) = β)
    (huniq : ∀ c (g g' : G.obj c) (p p' : P.obj c),
      smulApp G L g (q.app c p) = smulApp G L g' (q.app c p') →
        ∃ h : H.obj c, p' = smulApp H P h p ∧ g = mulApp G g' (φ.app c h)) :
    IsIso (restrictAlong q hq hY) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun y y' e => ?_, fun z => ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext β
    obtain ⟨g, p, rfl⟩ := hsurj c β
    refine (y.2 c b g _).trans (Eq.trans ?_ (y'.2 c b g _).symm)
    exact congrArg (smulApp G Y g) (congrArg (fun v => v.1.app c b p) e)
  · choose g p hp using hsurj
    have key : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (k : G.obj c) (r : P.obj c)
        (β : L.obj c), smulApp G L k (q.app c r) = β →
          smulApp G Y (g c β) (z.1.app c b (p c β)) = smulApp G Y k (z.1.app c b r) := by
      intro c b k r β hβ
      obtain ⟨h, hr, hg⟩ := huniq c (g c β) k (p c β) r ((hp c β).trans hβ.symm)
      rw [hr, z.2, hg, mulApp_smulApp]
      exact congrArg (smulApp G Y k) (hY c h _).symm
    refine ⟨⟨{ app := fun c b => ↾fun β => smulApp G Y (g c β) (z.1.app c b (p c β))
               naturality := fun {c d} θ b => ?_ }, fun c b k β => ?_⟩, ?_⟩
    · ext β
      have hn : z.1.app d (b ≫ θ) (P.map θ (p c β)) = Y.map θ (z.1.app c b (p c β)) :=
        congrArg (fun f => f (p c β)) (z.1.naturality θ b)
      have hβ : smulApp G L (G.map θ (g c β)) (q.app d (P.map θ (p c β))) = L.map θ β := by
        rw [NatTrans.naturality_apply q θ, ← map_smulApp, hp]
      refine (key d (b ≫ θ) _ _ _ hβ).trans ?_
      rw [hn]
      exact (map_smulApp G Y θ _ _).symm
    · show smulApp G Y _ _ = smulApp G Y k (smulApp G Y _ _)
      rw [← mulApp_smulApp]
      refine key c b _ _ _ ?_
      rw [mulApp_smulApp, hp]
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext r
      exact (key c b (oneApp G c) r _ (oneApp_smulApp G L _)).trans (oneApp_smulApp G Y _)


end CobordismLurie
