/-
Every two different circles of an extended surface can be glued.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoint

/-!
# Gluings of extended surfaces exist

The glued surface is the top of the space of a handle between the two circles.  Outside their open
discs the top of the cylinder maps onto it with the identifications of the gluing, and forgetting
the height gives the collapse.  The space of the handle carries the Lagrangian subspace across, so
the induced subspace is Lagrangian.

## Main results

* `BordismB.ParametrizedSurface.exists_gluing_iff_ne`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismPresentation.ModularFunctor Function Metric Set

noncomputable section

namespace BordismB.ParametrizedSurface

variable {S : ParametrizedSurface} {a b : S.index}

/-- The subspace induced on the pinched surface is carried across a bordism which maps onto it in
first cohomology. -/
private theorem map_comap_pinch_eq_pushLagrangian (X : SmoothModel S) {N : ClosedOrientedManifold 2}
    (B : BordismB X.surface N) (ρ : C(B.carrier, S.Pinched a b))
    (hin : ∀ y, ρ (B.inEnd (X.homeo y)) = S.pinch a b y)
    (hρ : Surjective (singularCohomologyB.map ℝ ℝ 1 ρ)) :
    (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (S.pinch a b))).map
      (singularCohomologyB.map ℝ ℝ 1 (ρ.comp B.outEnd)) = B.pushLagrangian X.lagrangian := by
  rw [show S.pinch a b = ρ.comp (B.inEnd.comp (X.homeo : C(S.surface.carrier, X.surface.carrier)))
    from ContinuousMap.ext fun y => (hin y).symm]
  simp only [singularCohomologyB.map_comp, Submodule.comap_comp, Submodule.map_comp]
  rw [Submodule.map_comap_eq_of_surjective hρ]
  rfl

/-- **`BordismB.ParametrizedSurface.Gluing` glues every two different circles**: some extended
surface is obtained from `S` by gluing `a` and `b` exactly when `a ≠ b`. -/
theorem exists_gluing_iff_ne : (∃ T, Nonempty (Gluing S a b T)) ↔ a ≠ b := by
  refine ⟨fun ⟨_, ⟨G⟩⟩ => G.ne, fun hab => ?_⟩
  obtain ⟨X⟩ := exists_smoothModel S
  obtain ⟨P⟩ := nonempty_discPlanes X
  obtain ⟨sp⟩ := (P.site hab).nonempty_spaceBordism
  obtain ⟨q, hq, hqc, hqs, hiff, hbot⟩ := P.exists_cylinderMap hab sp
  obtain ⟨p, hp, hpc, hps, hpi⟩ := P.exists_topPoint hab sp
  obtain ⟨ρ, hin, hρ, hρs⟩ := exists_pinchMap hab X sp.bordism q hqc hqs hiff hbot
  set A : Set X.surface.carrier := (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ
  set C : Set X.surface.carrier := X.disc a '' closedBall 0 1 ∪ X.disc b '' closedBall 0 1
  have hCA : ∀ {x}, x ∉ C → x ∈ A := fun hx h =>
    hx (h.imp (fun h => image_mono ball_subset_closedBall h)
      fun h => image_mono ball_subset_closedBall h)
  have hbody : ∀ {x}, x ∈ S.body → X.homeo x ∈ A := by
    rintro x hx (⟨z, hz, he⟩ | ⟨z, hz, he⟩) <;>
      exact hx (mem_iUnion.2 ⟨_, z, hz, X.homeo.injective he⟩)
  have hkeep : ∀ (j : {i // i ≠ a ∧ i ≠ b}) {z}, z ∈ closedBall (0 : ℂ) 1 → X.disc j z ∉ C := by
    rintro ⟨i, ha, hb⟩ z hz (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact ha ((X.disc_eq_iff hw hz).1 he).1.symm
    · exact hb ((X.disc_eq_iff hw hz).1 he).1.symm
  -- off the closed discs the map onto the top is injective
  have hinj : ∀ {x y}, x ∉ C → y ∈ A → p x = p y → x = y := by
    intro x y hx hy h
    rcases (hpi x (hCA hx) y hy).1 h with h | ⟨z, hz, h, -⟩ | ⟨z, hz, -, h⟩
    · exact h
    · exact absurd (Or.inl ⟨z, hz, h.symm⟩) hx
    · exact absurd (Or.inr ⟨_, by simpa [seamReflection] using hz, h.symm⟩) hx
  -- the collapse
  let collapse : C(sp.top.carrier, S.Pinched a b) := ρ.comp sp.bordism.outEnd
  have hcol : ∀ x ∈ A, collapse (p x) = S.pinch a b (X.homeo.symm x) := fun x hx => by
    have h1 : (x, (1 : ℝ)) ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨trivial, right_mem_Icc.2 zero_le_one⟩
    rw [← hρ _ h1]
    exact congrArg ρ (sp.injective_incl
      ((sp.incl_outEnd _).trans ((hp x hx).trans (hq _ h1).symm)))
  have hL := map_comap_pinch_eq_pushLagrangian X sp.bordism ρ hin hρs
  obtain ⟨βX, hβX, hX⟩ := X.isLagrangian
  have hβ := sp.top.isIntersectionForm_otherCupForm
  let T : ParametrizedSurface :=
    { surface := sp.top
      lagrangian := (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (S.pinch a b))).map
        (singularCohomologyB.map ℝ ℝ 1 collapse)
      isLagrangian := ⟨_, hβ, hL ▸ sp.bordism.isLagrangianB_pushLagrangian hβX hβ hX⟩
      index := {i // i ≠ a ∧ i ≠ b}
      disc := fun j z => p (X.disc j z)
      continuousOn_disc := fun j => hpc.comp
        (X.homeo.continuous.comp_continuousOn (S.continuousOn_disc j)) fun z hz => hCA (hkeep j hz)
      injOn_disc := fun j z hz w hw h =>
        ((X.disc_eq_iff hz hw).1 (hinj (hkeep j hz) (hCA (hkeep j hw)) h)).2
      disjoint_disc := fun i j hij => disjoint_left.2 <| by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
        exact hij (Subtype.ext
          ((X.disc_eq_iff hw hz).1 (hinj (hkeep j hw) (hCA (hkeep i hz)) h)).1.symm)
      preserves_disc := fun j z hz =>
        have hc : ContinuousAt (S.disc j) z := (S.continuousOn_disc j).continuousAt
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
        P.preservesOrientationAt_topPoint hab sp hp (X.homeo.continuous.continuousAt.comp hc)
          (hkeep j (ball_subset_closedBall hz))
          ((S.preserves_disc j z hz).comp_homeomorph hc X.preserves) }
  refine ⟨T, ⟨{
    ne := hab
    keep := Subtype.val
    injective_keep := Subtype.val_injective
    range_keep := ?_
    toFun := fun x => p (X.homeo x)
    continuousOn_toFun := hpc.comp X.homeo.continuous.continuousOn fun x hx => hbody hx
    image_body := ?_
    toFun_eq_iff := ?_
    toFun_disc := fun _ _ _ => rfl
    preserves := ?_
    collapse := collapse
    collapse_toFun := fun x hx => ?_
    collapse_disc := fun j z hz => ?_
    lagrangian_eq := rfl }⟩⟩
  · ext i
    simp [T, not_or]
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ h
      obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h
      have := hinj (hkeep j (ball_subset_closedBall hz)) (hbody hx) he
      exact hx (mem_iUnion.2 ⟨_, z, hz, X.homeo.injective this⟩)
    · obtain ⟨x, hx, rfl⟩ := hps (mem_univ y)
      obtain ⟨x, rfl⟩ := X.homeo.surjective x
      refine ⟨x, fun h => ?_, rfl⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      by_cases ha : i = a
      · exact hx (Or.inl ⟨z, hz, ha ▸ rfl⟩)
      by_cases hb : i = b
      · exact hx (Or.inr ⟨z, hz, hb ▸ rfl⟩)
      exact hy (mem_iUnion.2 ⟨⟨i, ha, hb⟩, z, hz, rfl⟩)
  · intro x hx y hy
    have cap : ∀ {u v}, u ∈ S.body →
        (CapPair X a b (X.homeo u) (X.homeo v) ↔ S.Seam a b u v) := by
      refine fun {u v} hu => ⟨?_, ?_⟩
      · rintro ⟨z, hz, h1, h2⟩
        obtain rfl : u = S.disc a z := X.homeo.injective h1
        exact ⟨z, mem_sphere_of_disc_mem_body a hz hu, rfl, X.homeo.injective h2⟩
      · rintro ⟨w, hw, rfl, rfl⟩
        exact ⟨w, sphere_subset_closedBall hw, rfl, rfl⟩
    rw [hpi _ (hbody hx) _ (hbody hy), X.homeo.injective.eq_iff, cap hx, cap hy]
  · intro φ z hz hc hφ
    refine P.preservesOrientationAt_topPoint hab sp hp (X.homeo.continuous.continuousAt.comp hc)
      ?_ (hφ.comp_homeomorph hc X.preserves)
    rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩) <;>
      exact hz (mem_iUnion.2 ⟨_, w, hw, X.homeo.injective h⟩)
  · exact (hcol _ (hbody hx)).trans (congrArg _ (X.homeo.symm_apply_apply x))
  · exact (hcol _ (hCA (hkeep j hz))).trans (congrArg _ (X.homeo.symm_apply_apply _))

end BordismB.ParametrizedSurface

end
