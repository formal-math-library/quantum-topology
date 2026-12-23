import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.LittleDiscs

/-!
# Little discs are faithfully families of balls

The functor from little discs to families of balls is injective on objects and on the simplices
of the spaces of maps, hence so is the map of coherent nerves: an affine map of the ball with its
path of scalar matrices determines the centre and the radius.

## Main results

* `Canon.LittleDiscs.toBalls_injective`, `Canon.LittleDiscs.toFrOp_injective`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open FactorizationHomology (FrFam Piece Emb1 BallMap ballHomeomorph)

noncomputable section

namespace CategoryTheory.EnrichedFunctor

/-- Composition with an enriched functor injective on objects and on spaces of maps is
injective. -/
theorem comp_left_injective {A B C : Type*} [EnrichedCategory SSet.{0} A]
    [EnrichedCategory SSet.{0} B] [EnrichedCategory SSet.{0} C]
    (F : EnrichedFunctor SSet.{0} B C) (ho : Function.Injective F.obj)
    (hm : ∀ X Y, Mono (F.map X Y)) :
    Function.Injective fun S : EnrichedFunctor SSet.{0} A B ↦
      EnrichedFunctor.comp SSet.{0} S F := by
  intro S S' h
  rcases S with ⟨o, m, h₁, h₂⟩
  rcases S' with ⟨o', m', h₁', h₂'⟩
  obtain rfl : o = o' := funext fun x ↦ ho (congrArg (fun T ↦ T.obj x) h :)
  obtain rfl : m = m' := funext fun x ↦ funext fun y ↦ (hm (o x) (o y)).right_cancellation _ _ (by
    simp only [EnrichedFunctor.comp, EnrichedFunctor.mk.injEq, heq_eq_eq, true_and] at h
    exact congrFun (congrFun h x) y)
  rfl

end CategoryTheory.EnrichedFunctor

namespace Canon.LittleDiscs

variable {n l : ℕ} {X Y : SegalGamma}

/-- A family of discs is determined by the morphisms of balls it gives. -/
theorem toBalls_injective {f g : RectilinearFamily n X Y l}
    (h : ∀ s, f.toBalls s = g.toBalls s) : f = g := by
  have hidx : f.map = g.map := SegalGamma.Hom.ext (by
    rw [← f.index_toBalls (stdSimplex.vertex 0), h, g.index_toBalls])
  have key : ∀ i j, f.map.toFun i = some j → ∀ s,
      f.centre i s = g.centre i s ∧ f.radius i s = g.radius i s := by
    intro i j hj s
    have hj' : g.map.toFun i = some j := by rw [← hidx, hj]
    have e := congrArg (fun φ ↦ φ.1 i) (h s)
    rw [f.toBalls_of_some s hj, g.toBalls_of_some s hj'] at e
    have e' : (Emb1.ballAffine (f.ballMap i j hj s)) = Emb1.ballAffine (g.ballMap i j hj' s) :=
      eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2
    let o : Disc n := ⟨0, by simp⟩
    let p := ballHomeomorph n o
    have e₁ : ∀ ρ : BallMap n, (ballHomeomorph n).symm ((Emb1.ballAffine ρ).map p) = ρ.apply o :=
      fun ρ ↦ by
        show (ballHomeomorph n).symm (ballHomeomorph n (ρ.apply ((ballHomeomorph n).symm p))) = _
        simp [p]
    have hc : (f.ballMap i j hj s).apply o = (g.ballMap i j hj' s).apply o := by
      rw [← e₁, ← e₁, e']
    have hc' : f.centre i s = g.centre i s := by
      have := congrArg Subtype.val hc
      simpa [BallMap.apply_coe, RectilinearFamily.ballMap, o] using this
    refine ⟨hc', ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [f.radius_of_dim_zero hn, g.radius_of_dim_zero hn]
    · have e₂ : ∀ ρ : BallMap n,
          (((Emb1.ballAffine ρ).path (p, 1) : FactorizationHomology.GLn n) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ ↦ 1) ⟨0, hn⟩ = ρ.1.2 := fun ρ ↦ by
        show ((FactorizationHomology.scalarPower ρ.1.2 ρ.2.1 ((1 : unitInterval) : ℝ) :
          FactorizationHomology.GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ ↦ 1) ⟨0, hn⟩ = _
        simp [FactorizationHomology.scalarPower_apply]
      exact (e₂ (f.ballMap i j hj s)).symm.trans
        ((congrArg (fun a ↦ ((a.path (p, 1) : FactorizationHomology.GLn n) :
          (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ ↦ 1) ⟨0, hn⟩) e').trans (e₂ _))
  refine RectilinearFamily.ext hidx (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    rcases hi : f.map.toFun i with - | j
  · rw [f.centre_of_none i hi, g.centre_of_none i (hidx ▸ hi)]
  · exact ContinuousMap.ext fun s ↦ (key i j hi s).1
  · rw [f.radius_of_none i hi, g.radius_of_none i (hidx ▸ hi)]
  · exact ContinuousMap.ext fun s ↦ (key i j hi s).2

theorem mono_toFrFam_map (X Y : LittleDiscs n) : Mono ((toFrFam n).map X Y) := by
  have : ∀ d, Mono (((toFrFam n).map X Y).app d) := fun d ↦
    (mono_iff_injective _).2 fun f g h ↦ toBalls_injective fun s ↦
      (toFrFam_simplexMap f s).symm.trans ((congrArg (FrFam.simplexMap · s) h).trans
        (toFrFam_simplexMap g s))
  exact NatTrans.mono_of_mono_app _

/-- The map of nerves is injective. -/
theorem toFrOp_injective (d : SimplexCategoryᵒᵖ) : Function.Injective ((toFrOp n).app d) := by
  refine EnrichedFunctor.comp_left_injective (toFrFam n) ?_ fun X Y ↦ mono_toFrFam_map X Y
  rintro ⟨a⟩ ⟨b⟩ h
  obtain rfl : a = b := congrArg (fun F : FrFam.{0} n ↦ F.card) h
  rfl

instance mono_toFrOp (n : ℕ) : Mono (toFrOp n) :=
  have : ∀ d, Mono ((toFrOp n).app d) := fun d ↦ (mono_iff_injective _).2 (toFrOp_injective d)
  NatTrans.mono_of_mono_app _

end Canon.LittleDiscs
