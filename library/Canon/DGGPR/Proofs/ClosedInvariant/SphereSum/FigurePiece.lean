/-
The graph of a part of a cut cobordism in a model over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutModel
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# Parts of cuts in models

A part `P` of a cobordism `X'` that maps to `X` outside a closed set is read in a model `N`, and
`X` in a model `M`.  Outside the set the image in `M` of the graph of the part is the image of
its graph in `N`, and in a ball inside the part the graph in `N` shows what `X'` shows there.

## Main results

* `DGGPR.SphereSum.strands_piece`, `DGGPR.SphereSum.coupons_piece`: outside the set.
* `DGGPR.SphereSum.ball_piece`: in a ball.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Metric

noncomputable section

universe v u

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A push of coloured points with two vectors, between any models. -/
private theorem strand_comp {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {EA EB ED : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup ED] [NormedSpace ℝ ED]
    {HA HB HD : Type*} [TopologicalSpace HA] [TopologicalSpace HB] [TopologicalSpace HD]
    [ChartedSpace HA A] [ChartedSpace HB B] [ChartedSpace HD D]
    {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB}
    {ID : ModelWithCorners ℝ ED HD} {f : A → B} {g : B → D} {h : A → D} {κ : Type*}
    (z : Σ x : A, TangentSpace IA x × TangentSpace IA x × κ)
    (hf : MDifferentiableAt IA IB f z.1) (hg : MDifferentiableAt IB ID g (f z.1))
    (heq : h =ᶠ[𝓝 z.1] g ∘ f) :
    (⟨g (f z.1), mfderiv IB ID g (f z.1) (mfderiv IA IB f z.1 z.2.1),
      mfderiv IB ID g (f z.1) (mfderiv IA IB f z.1 z.2.2.1), z.2.2.2⟩ :
      Σ x : D, TangentSpace ID x × TangentSpace ID x × κ) =
    ⟨h z.1, mfderiv IA ID h z.1 z.2.1, mfderiv IA ID h z.1 z.2.2.1, z.2.2.2⟩ := by
  obtain ⟨x, a, b, c⟩ := z
  have key : ∀ (y : D) (_ : y = g (f x)) (L : EA →L[ℝ] ED)
      (_ : L = (mfderiv IB ID g (f x)).comp (mfderiv IA IB f x)),
      (⟨g (f x), mfderiv IB ID g (f x) (mfderiv IA IB f x a),
        mfderiv IB ID g (f x) (mfderiv IA IB f x b), c⟩ :
        Σ x : D, TangentSpace ID x × TangentSpace ID x × κ) = ⟨y, L a, L b, c⟩ := by
    rintro y rfl L rfl
    rfl
  exact key _ heq.self_of_nhds _ (heq.mfderiv_eq.trans (mfderiv_comp x hg hf))

/-- Two maps of space equal in the ball of radius four have the same differentials there. -/
private theorem mfderiv_eq_of_eqOn {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]
    {f g : ℝ × ℝ × ℝ → N} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f)
    (hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) g) (h : EqOn f g (spaceBall 4)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ spaceBall 4) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f p : (ℝ × ℝ × ℝ) →L[ℝ] E3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) g p := by
  have hconv : Convex ℝ (spaceBall 4) := by
    rw [← image_coords3_closedBall (by norm_num : (0 : ℝ) ≤ 4)]
    exact (convex_closedBall (0 : E3) 4).linear_image (Knot.coords3).toLinearMap
  have hint : (interior (spaceBall 4)).Nonempty := by
    refine ⟨0, interior_maximal (fun q (hq : sqRadius q < 16) =>
      le_of_le_of_eq hq.le (by norm_num)) (isOpen_lt continuous_sqRadius continuous_const) ?_⟩
    show sqRadius 0 < 16
    norm_num [sqRadius]
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (spaceBall 4) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffWithinAt_convex hconv hint (subset_closure hp))
  rw [← mfderivWithin_eq_mfderiv hu (hf p), ← mfderivWithin_eq_mfderiv hu (hg p)]
  exact mfderivWithin_congr h (h hp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X X' P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {j : P.toBordismB.carrier → X'.toBordismB.carrier}
  {e : X'.toBordismB.carrier → X.toBordismB.carrier} {M N : ClosedOrientedManifold 3}
  {f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier}
  {g : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier}
  {hg : P.toBordismB.orientation.Preserves N.orientation g} {e₀ : N.carrier → M.carrier}
  {T : InManifold C P.toBordismB.orientation} {K : Set X'.toBordismB.carrier} {B : Set N.carrier}
  (hj : X'.IsPart P j) (hT : P.HasClosedGraph T)

include hj hT

/-- **Outside the set the ribbons of a part go onto their image.** -/
theorem strands_piece (hK : IsClosed K)
    (he : ∀ p ∉ K, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e p)
    (hB : ∀ x, g x ∈ B ↔ j x ∈ K) (hout : ∀ x, j x ∉ K → e₀ (g x) = f (e (j x))) :
    pushStrand e₀ '' {z ∈ (T.mapDiffeomorph g hg).strands | z.1 ∉ B} =
      (fun z => (⟨f z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) f z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡 3) f z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)) ''
        ((X'.graph.figure.part (range j ∩ Kᶜ)).map e).1 := by
  rw [← BordismFigure.part_part, hj.figure, BordismFigure.part_map,
    show P.graph.figure = T.figure from hT.symm]
  have hjd := hj.isLocalDiffeomorph.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hopen : IsOpen (j ⁻¹' Kᶜ) :=
    hK.isOpen_compl.preimage hj.isLocalDiffeomorph.contMDiff.continuous
  have hev : ∀ x, j x ∉ K → f ∘ e ∘ j =ᶠ[𝓝 x] e₀ ∘ g := fun x hx =>
    eventually_of_mem (hopen.mem_nhds hx) fun y hy => (hout y hy).symm
  have he₀ : ∀ x, j x ∉ K → MDifferentiableAt (𝓡 3) (𝓡 3) e₀ (g x) := fun x hx => by
    have hc : MDifferentiableAt (𝓡 3) (𝓡 3) (f ∘ e ∘ j ∘ g.symm) (g x) := by
      refine (f.mdifferentiable (by simp) _).comp _ (MDifferentiableAt.comp _ ?_
        ((hjd _).comp _ (g.symm.mdifferentiable (by simp) _)))
      simp only [comp_apply, Diffeomorph.symm_apply_apply]
      exact (he _ hx).mdifferentiableAt (by simp)
    refine hc.congr_of_eventuallyEq (eventually_of_mem
      ((hopen.preimage g.symm.continuous).mem_nhds (by simpa using hx)) fun y hy => ?_)
    simpa using hout _ hy
  have hfe : ∀ (w : Σ x : P.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C), j w.1 ∉ K →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) (f ∘ e) (j w.1) := fun w hw =>
    (f.mdifferentiable (by simp) _).comp _ ((he _ hw).mdifferentiableAt (by simp))
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hwB⟩, rfl⟩
    have hwK : j w.1 ∉ K := fun hm => hwB ((hB _).2 hm)
    refine ⟨_, ⟨_, ⟨w, ⟨hw, hwK⟩, rfl⟩, rfl⟩, ?_⟩
    exact ((strand_comp _ ((he _ hwK).mdifferentiableAt (by simp))
      (f.mdifferentiable (by simp) _) (EventuallyEq.refl _ _)).trans
      (strand_comp w (hjd _) (hfe w hwK) (EventuallyEq.refl _ _))).trans
      (strand_comp w (g.mdifferentiable (by simp) _) (he₀ _ hwK) (hev _ hwK)).symm
  · rintro ⟨_, ⟨_, ⟨w, ⟨hw, hwK⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨w, hw, rfl⟩, fun hm => hwK ((hB _).1 hm)⟩, ?_⟩
    exact (strand_comp w (g.mdifferentiable (by simp) _) (he₀ _ hwK) (hev _ hwK)).trans
      ((strand_comp _ ((he _ hwK).mdifferentiableAt (by simp))
        (f.mdifferentiable (by simp) _) (EventuallyEq.refl _ _)).trans
        (strand_comp w (hjd _) (hfe w hwK) (EventuallyEq.refl _ _))).symm

/-- **Outside the set the coupons of a part go onto their image.** -/
theorem coupons_piece (hB : ∀ x, g x ∈ B ↔ j x ∈ K)
    (hout : ∀ x, j x ∉ K → e₀ (g x) = f (e (j x))) :
    {w : (unitSquare → M.carrier) × Arrow C | ∃ w₀ ∈ (T.mapDiffeomorph g hg).coupons,
        (∀ q, w₀.1 q ∉ B) ∧ w.2 = w₀.2 ∧ IsSameCoupon (e₀ ∘ w₀.1) w.1} =
      (fun w => (f ∘ w.1, w.2)) '' ((X'.graph.figure.part (range j ∩ Kᶜ)).map e).2 := by
  rw [← BordismFigure.part_part, hj.figure, BordismFigure.part_map,
    show P.graph.figure = T.figure from hT.symm]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hwB, hz, ρ, hρ, hb, hm⟩
    have hwK : ∀ q, j (w.1 q) ∉ K := fun q hq => hwB q ((hB _).2 hq)
    refine ⟨_, ⟨_, ⟨(w.1 ∘ ρ, w.2), ⟨T.mem_coupons_of_isSameCoupon (f := w.2) hw
      ⟨ρ, fun _ => rfl, hb, hm⟩, fun q => hwK (ρ q)⟩, rfl⟩, rfl⟩, ?_⟩
    refine Prod.ext (funext fun q => ?_) hz.symm
    show f (e (j (w.1 (ρ q)))) = z.1 q
    rw [hρ q, ← hout _ (hwK (ρ q))]
    rfl
  · rintro ⟨_, ⟨_, ⟨w, ⟨hw, hwK⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, fun q hm => hwK q ((hB _).1 hm), rfl, ?_⟩
    have hc : e₀ ∘ g ∘ w.1 = f ∘ e ∘ j ∘ w.1 := funext fun q => hout _ (hwK q)
    show IsSameCoupon (e₀ ∘ g ∘ w.1) (f ∘ e ∘ j ∘ w.1)
    rw [hc]
    exact IsSameCoupon.refl _

/-- The coupons of a part avoid what those of the cobordism avoid. -/
theorem collar_piece {S : Set X'.toBordismB.carrier}
    (hS : ∀ w ∈ X'.graph.figure.2, ∀ q, w.1 q ∉ S) (hB : ∀ x, g x ∈ B → j x ∈ S) :
    ∀ w ∈ (T.mapDiffeomorph g hg).coupons, ∀ q, w.1 q ∉ B := by
  rintro _ ⟨w, hw, rfl⟩ q hq
  have hw' := (congrArg Prod.snd hj.figure).superset
    (mem_image_of_mem _ ((congrArg Prod.snd hT).subset hw))
  exact hS _ hw'.1 q (hB _ hq)

/-- **In a ball inside a part its graph shows what the cobordism shows there.** -/
theorem ball_piece {χ : ℝ × ℝ × ℝ → X'.toBordismB.carrier} {ψ : E3 → N.carrier}
    {co : ℝ × ℝ × ℝ → E3} {G : Figure C} (hχ : IsSpaceChart X'.toBordismB.orientation χ)
    (hr : range χ ⊆ range j) (hψ : MDifferentiable (𝓡 3) (𝓡 3) ψ)
    (hco : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) co)
    (heq : ∀ z ∈ spaceBall 4, ∀ x, j x = χ z → g x = ψ (co z))
    (hB : ∀ x, g x ∈ B ↔ j x ∈ χ '' spaceBall 4)
    (hG : X'.graph.figure.part (χ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) χ G) :
    ({z ∈ (T.mapDiffeomorph g hg).strands | z.1 ∈ B},
      {w ∈ (T.mapDiffeomorph g hg).coupons | ∀ q, w.1 q ∈ B}) =
      Figure.image (𝓡 3) (ψ ∘ co) G := by
  choose χ₀ hχ₀ using fun z => hr (mem_range_self z)
  have hcomp : j ∘ χ₀ = χ := funext hχ₀
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ := fun z =>
    Manifold.isLocalDiffeomorphAt_of_comp_left hj.injective (hj.isLocalDiffeomorph _)
      (by rw [hcomp]; exact hχ.isLocalDiffeomorph z)
  have hi : Function.Injective χ₀ := fun a b hab => hχ.injective (by rw [← hχ₀, ← hχ₀, hab])
  have hG₀ : P.graph.figure.part (χ₀ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) χ₀ G := by
    refine BordismFigure.map_injective hj.injective (fun x => ?_) ?_
    · rw [← (hj.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hj.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
    · show BordismFigure.map j _ = BordismFigure.map j _
      rw [← BordismFigure.part_image hj.injective hj.figure, ← image_comp, hcomp, hG, ← hcomp,
        Figure.image_comp χ₀ j G (fun z _ => (hl z.1).mdifferentiableAt (by simp))
          (fun z _ => (hj.isLocalDiffeomorph _).mdifferentiableAt (by simp))]
      rfl
  have hBi : B = g '' (χ₀ '' spaceBall 4) := by
    ext y
    obtain ⟨x, rfl⟩ : y ∈ range g := g.surjective y
    have hgi : Function.Injective g := g.injective
    rw [hB, hgi.mem_set_image, ← hj.injective.mem_set_image (s := χ₀ '' spaceBall 4),
      ← image_comp, hcomp]
  have heq₀ : ∀ z ∈ spaceBall 4, g (χ₀ z) = ψ (co z) := fun z hz => heq z hz _ (hχ₀ z)
  have hzb : ∀ z ∈ G.1, z.1 ∈ spaceBall 4 := fun z hz =>
    hi.mem_set_image.1 ((congrArg Prod.fst hG₀).superset (mem_image_of_mem _ hz)).2
  have hwb : ∀ w ∈ G.2, ∀ q, w.1 q ∈ spaceBall 4 := fun w hw q =>
    hi.mem_set_image.1 (((congrArg Prod.snd hG₀).superset
      (show (χ₀ ∘ w.1, w.2) ∈ (Figure.image (𝓡∂ (2 + 1)) χ₀ G).2 from
        ⟨w, hw, rfl, IsSameCoupon.refl _⟩)).2 q)
  have hTs : T.strands = P.graph.figure.1 := congrArg Prod.fst hT
  have hTc : T.coupons = P.graph.figure.2 := congrArg Prod.snd hT
  have h1 : ({z ∈ (T.mapDiffeomorph g hg).strands | z.1 ∈ B},
      {w ∈ (T.mapDiffeomorph g hg).coupons | ∀ q, w.1 q ∈ B}) =
      Figure.image (𝓡 3) (g ∘ χ₀) G := by
    rw [Figure.image_comp χ₀ g G (fun z _ => (hl z.1).mdifferentiableAt (by simp))
      (fun z _ => g.mdifferentiable (by simp) _), ← hG₀, hBi]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hTs ▸ hz₀, g.injective.mem_set_image.1 hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
      exact ⟨⟨z₀, hTs.symm ▸ hz₀, rfl⟩, mem_image_of_mem _ hz⟩
    · rintro ⟨⟨w₀, hw₀, rfl⟩, hw⟩
      exact ⟨w₀, ⟨hTc ▸ hw₀, fun q => g.injective.mem_set_image.1 (hw q)⟩, rfl⟩
    · rintro ⟨w₀, ⟨hw₀, hw⟩, rfl⟩
      exact ⟨⟨w₀, hTc.symm ▸ hw₀, rfl⟩, fun q => mem_image_of_mem _ (hw q)⟩
  rw [h1]
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have hd := mfderiv_eq_of_eqOn (N := N.carrier)
      ((g.mdifferentiable (by simp)).comp (hl.mdifferentiable (by simp)))
      (hψ.comp hco) heq₀ (hzb z hz)
    have key : ∀ (y : N.carrier) (_ : y = g (χ₀ z.1)) (L : (ℝ × ℝ × ℝ) →L[ℝ] E3)
        (_ : L = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (g ∘ χ₀) z.1),
        (⟨g (χ₀ z.1), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (g ∘ χ₀) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (g ∘ χ₀) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : N.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
        ⟨y, L z.2.1, L z.2.2.1, z.2.2.2⟩ := by
      rintro y rfl L rfl
      rfl
    exact key _ (heq₀ _ (hzb z hz)).symm _ hd.symm
  · constructor <;> rintro ⟨w₀, hw₀, ha, hs⟩ <;> refine ⟨w₀, hw₀, ha, ?_⟩
    · have hc : ψ ∘ co ∘ w₀.1 = g ∘ χ₀ ∘ w₀.1 := funext fun q => (heq₀ _ (hwb w₀ hw₀ q)).symm
      exact hc.symm ▸ hs
    · have hc : ψ ∘ co ∘ w₀.1 = g ∘ χ₀ ∘ w₀.1 := funext fun q => (heq₀ _ (hwb w₀ hw₀ q)).symm
      exact hc ▸ hs

end DGGPR.SphereSum

end
