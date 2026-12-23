/-
Pictures pulled back along an exterior map.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Bridge.Proofs.Manifold.SmoothOrientation

/-!
# Pictures pulled back along an exterior map

A graph in space and a ribbon graph of a piece correspond through a map of the graph into a glued
manifold.  If the gluing is an injective positive local diffeomorphism where the ribbons are and
the map has a lift to the piece at the ribbons, the lift pictures the ribbon graph.

## Main definitions

* `DGGPR.SphereSum.dmap`: the differential on the vectors of space.

## Main results

* `DGGPR.SphereSum.isPositiveFrame_frame3_iff`, `DGGPR.SphereSum.mem_Icc_of_unitSquare`
* `DGGPR.SphereSum.isPicturedAlong_of_lift`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Filter Function Module RibbonGraphB
open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open Canon.Skein (RibbonPicture)
open RibbonSkein.OtherBridge (labelArrow frame3)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Differentials

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [TopologicalSpace Y]
  [ChartedSpace E3 Y] [TopologicalSpace Z] [ChartedSpace E3 Z]

/-- The differential on the vectors of space. -/
abbrev dmap (F : X → Y) (x : X) (w : E3) : E3 := mfderiv (𝓡 3) (𝓡 3) F x w

/-- The differential scales vectors. -/
theorem dmap_smul (F : X → Y) (x : X) (c : ℝ) (w : E3) :
    dmap F x (c • w) = c • dmap F x w :=
  (mfderiv (𝓡 3) (𝓡 3) F x).map_smul c w

/-- The differential adds vectors. -/
theorem dmap_add (F : X → Y) (x : X) (w w' : E3) :
    dmap F x (w + w') = dmap F x w + dmap F x w' :=
  (mfderiv (𝓡 3) (𝓡 3) F x).map_add w w'

/-- The differential of a composite. -/
theorem dmap_comp {g : Y → Z} {F : X → Y} {x : X}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (F x)) (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F x)
    (w : E3) : dmap (fun y => g (F y)) x w = dmap g (F x) (dmap F x w) :=
  DFunLike.congr_fun (mfderiv_comp x hg hF) w

/-- Maps with one germ have one differential. -/
theorem dmap_congr {F F' : X → Y} {x : X} (h : F =ᶠ[𝓝 x] F') (w : E3) :
    dmap F x w = dmap F' x w :=
  DFunLike.congr_fun h.mfderiv_eq w

end Differentials

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}

/-- A map that preserves orientation at a point keeps the positive frames there. -/
theorem isPositiveFrame_frame3_iff {e : N → M} {x : N}
    (he : Canon.PreservesOrientationAt oN.toOther oM.toOther e x) (a b c : E3) :
    Canon.IsPositiveFrame (oN.toFun x) (frame3 (x := x) a b c) ↔
      Canon.IsPositiveFrame (oM.toFun (e x))
        (frame3 (x := e x) (dmap e x a) (dmap e x b) (dmap e x c)) := by
  obtain ⟨hdim, hiff⟩ := he
  have key : (Canon.frameMap (Canon.differential (𝓡 3) (𝓡 3) e x).toLinearMap hdim
      (frame3 (x := x) a b c) : Fin (finrank ℝ E3) → E3) =
      frame3 (x := e x) (dmap e x a) (dmap e x b) (dmap e x c) := by
    funext k
    simp only [Canon.frameMap, frame3, Fin.cast_cast]
    generalize Fin.cast _ k = m
    fin_cases m <;> rfl
  exact (hiff _).trans (iff_of_eq (congrArg (Canon.IsPositiveFrame (oM.toFun (e x))) key))

/-- A point of the unit square is one of the rectangle between zero and one. -/
theorem mem_Icc_of_unitSquare (q : unitSquare) : (q : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  exact ⟨⟨h1, h3⟩, h2, h4⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A lift pictures.**  If the ribbons of `S` and of `T` correspond through `FX` and `e`, which
is an injective positive local diffeomorphism on `A`, the coupons through `F`, and at the ribbons
`F` is a continuous lift of `FX` into `A`, then `F` pictures `T` by `S`. -/
theorem isPicturedAlong_of_lift {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}
    {T : InManifold C oN} {e : N → M} {FX : E3 → M} {F : E3 → N} {A : Set N} (hA : InjOn e A)
    (hl : ∀ p ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e p)
    (hpos : ∀ p ∈ A, Canon.PreservesOrientationAt oN.toOther oM.toOther e p)
    (hF : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, F d.framed.proj ∈ A ∧
      (fun x => e (F x)) =ᶠ[𝓝 d.framed.proj] FX ∧ ContinuousAt F d.framed.proj ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) FX d.framed.proj)
    (hto : ∀ z ∈ T.strands, z.1 ∈ A ∧ ∃ d ∈ (RibbonPicture.ofGraph S.1).ribbons,
      e z.1 = FX d.framed.proj ∧
      dmap e z.1 z.2.1 = dmap FX d.framed.proj d.direction.2 ∧ z.2.2.2 = d.colour ∧
      Canon.IsPositiveFrame (oM.toFun (e z.1)) (frame3 (x := e z.1)
        (dmap e z.1 z.2.1) (dmap FX d.framed.proj d.framed.2) (dmap e z.1 z.2.2.1)))
    (hfrom : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, ∃ z ∈ T.strands,
      e z.1 = FX d.framed.proj ∧
      dmap e z.1 z.2.1 = dmap FX d.framed.proj d.direction.2 ∧ z.2.2.2 = d.colour)
    (hcoupons : T.coupons = {w | ∃ c, w.2 = labelArrow (S.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => F (S.1.coupon c q)) w.1}) :
    IsPicturedAlong F S T := by
  have hfac : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, ∀ v : E3,
      dmap FX d.framed.proj v = dmap e (F d.framed.proj) (dmap F d.framed.proj v) := by
    intro d hd v
    obtain ⟨hp, heq, hct, hFX⟩ := hF d hd
    set u := d.framed.proj
    have hval : e (F u) = FX u := heq.self_of_nhds
    have hFeq : F =ᶠ[𝓝 u] fun x => (hl _ hp).localInverse (FX x) := by
      filter_upwards [heq, hct.eventually (hl _ hp).localInverse_eventuallyEq_left] with x hx hx'
      rw [← hx]
      exact hx'.symm
    have hinv : MDifferentiableAt (𝓡 3) (𝓡 3) (hl _ hp).localInverse (FX u) :=
      hval ▸ (hl _ hp).localInverse_mdifferentiableAt (by simp)
    rw [← dmap_comp ((hl _ hp).mdifferentiableAt (by simp))
      ((hinv.comp u hFX).congr_of_eventuallyEq hFeq)]
    exact (dmap_congr heq v).symm
  have huniq : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, ∀ p ∈ A, e p = FX d.framed.proj →
      F d.framed.proj = p := fun d hd p hp he =>
    hA (hF d hd).1 hp ((hF d hd).2.1.self_of_nhds.trans he.symm)
  have hinj : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, ∀ a b : E3,
      dmap e (F d.framed.proj) a = dmap e (F d.framed.proj) b → a = b := fun d hd a b hab =>
    ((hl _ (hF d hd).1).bijective_mfderiv (by simp)).1 hab
  have hmem : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, ∀ z ∈ T.strands,
      e z.1 = FX d.framed.proj → F d.framed.proj = z.1 := fun d hd z hz he =>
    huniq d hd _ (hto z hz).1 he
  refine ⟨?_, hcoupons, fun z hz => ?_, fun i t ht r hr => ?_⟩
  · rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure,
      ← RibbonPicture.points_ofGraph]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨-, d, hd, he, -⟩ := hto z hz
      exact ⟨_, .inl ⟨d, hd, rfl⟩, hmem d hd z hz he⟩
    · refine iUnion₂_subset fun w hw => ?_
      obtain ⟨c, -, ρ, hρ, -⟩ := hcoupons.subset hw
      rintro _ ⟨q, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (ρ q).2
      exact ⟨_, .inr (mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩, ⟨(ρ q).1, ⟨h1, h3⟩, h2, h4⟩, rfl⟩), (hρ q).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨d, hd, rfl⟩ | hu := hu
      · obtain ⟨z, hz, he, -⟩ := hfrom d hd
        exact .inl ⟨z, hz, (hmem d hd z hz he).symm⟩
      obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hu
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
      exact .inr (mem_iUnion₂.2
        ⟨(fun q : unitSquare => F (S.1.coupon c q), labelArrow (S.1.label c)),
        hcoupons.ge ⟨c, rfl, IsSameCoupon.refl _⟩, ⟨p.1, ⟨h1, h3⟩, h2, h4⟩, rfl⟩)
  · obtain ⟨hzA, _, ⟨i, t, ht, r, hr, rfl⟩, h1, h2, h3, h4⟩ := hto z hz
    set d : Canon.Skein.RibbonPoint C (𝓡 3) E3 :=
      (S.1.band i t, ⟨S.1.curve i t, r • S.1.velocity i t⟩, S.1.strandColour i)
    have hd : d ∈ (RibbonPicture.ofGraph S.1).ribbons := ⟨i, t, ht, r, hr, rfl⟩
    obtain ⟨x, a, n, col⟩ := z
    obtain rfl : F d.framed.proj = x := hmem d hd _ hz h1
    change dmap e (F d.framed.proj) a =
      dmap FX d.framed.proj (r • S.1.velocity i t) at h2
    rw [hfac d hd] at h2
    have ha := hinj d hd _ _ h2
    refine ⟨i, t, ht, r, hr, rfl, ha, h3, ?_⟩
    refine (isPositiveFrame_frame3_iff (hpos _ hzA) _ _ _).2 ?_
    change Canon.IsPositiveFrame (oM.toFun (e (F d.framed.proj))) (frame3
      (x := e (F d.framed.proj)) (dmap e (F d.framed.proj) a)
      (dmap FX d.framed.proj d.framed.2) (dmap e (F d.framed.proj) n)) at h4
    exact (congrArg (fun v : E3 => Canon.IsPositiveFrame (oM.toFun (e (F d.framed.proj)))
      (frame3 (x := e (F d.framed.proj)) (dmap e (F d.framed.proj) a) v
        (dmap e (F d.framed.proj) n))) (hfac d hd _)).mp h4
  · set d : Canon.Skein.RibbonPoint C (𝓡 3) E3 :=
      (S.1.band i t, ⟨S.1.curve i t, r • S.1.velocity i t⟩, S.1.strandColour i)
    have hd : d ∈ (RibbonPicture.ofGraph S.1).ribbons := ⟨i, t, ht, r, hr, rfl⟩
    obtain ⟨z, hz, h1, h2, h3⟩ := hfrom d hd
    obtain ⟨x, a, n, col⟩ := z
    obtain rfl : F d.framed.proj = x := hmem d hd _ hz h1
    change dmap e (F d.framed.proj) a = dmap FX d.framed.proj (r • S.1.velocity i t) at h2
    rw [hfac d hd] at h2
    change col = S.1.strandColour i at h3
    obtain rfl := hinj d hd _ _ h2
    exact ⟨n, h3 ▸ hz⟩

end DGGPR.SphereSum

end
