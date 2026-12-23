import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.RelativeProductComposite
import Canon.Lemmas.Checks.InfinityCat.RelativeProductStars
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp

/-!
# The fibres of a monoidal ∞-category over an ∞-operad

Let `p : C ⟶ O` be an `O`-monoidal ∞-category, and let `ρ i : x ⟶ X i` be inert edges of `O` over
the projections of `{*, 1, …, n}` to its points.  Objects of the fibres over the `X i` are the ends
of coCartesian edges over the `ρ i` out of one object, which they exhibit as a product relative to
`p` (Lurie, *Higher algebra*, Remark 2.1.2.11).  So the functors of the `ρ i` identify the fibre
over `x` with the product of the fibres over the `X i` (Proposition 2.1.2.12 there).

## Main results

* `ComplementaryLemmas.TensorFunctor.exists_isCoCartesianEdge`, `.isRelativeProduct`: the two conditions.
* `ComplementaryLemmas.TensorFunctor.exists_isEquivalence_pi_lift`: the fibre as a product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FurtherTheory.InertLifts

namespace ComplementaryLemmas.TensorFunctor

/-- Edges with a common source are the rays of a star. -/
theorem exists_star {S : SSet.{u}} {n : ℕ} {x : S _⦋0⦌} {X : Fin n → S _⦋0⦌}
    (e : ∀ i, Edge x (X i)) :
    ∃ w : Star.{u} n ⟶ S, w.app _ (Star.centre n) = x ∧ (∀ i, w.app _ (Star.leaf i) = X i) ∧
      ∀ i, w.app _ (Star.rayEdge i).edge = (e i).edge := by
  have h : ∀ i, ι₀ ≫ snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (e i).edge = SSet.const x := fun i => by
    rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, (e i).src_eq]
  let w : Star.{u} n ⟶ S := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ Star.desc _ _ h
  have hw (i) : w.app _ (Star.rayEdge i).edge = (e i).edge := by
    have hr : Star.ray i ≫ w = SSet.yonedaEquiv.symm (e i).edge := by
      refine Eq.trans ?_ ((lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫=
        Star.ray_desc _ _ h i).trans ((lift_snd_assoc _ _ _).trans (Category.id_comp _)))
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_fst,
        Category.comp_id, Category.id_comp]
      exact congrArg (fun t => lift _ t ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ hr).trans (Equiv.apply_symm_apply _ _))
  refine ⟨w, ?_, fun i => ?_, hw⟩
  · exact (congrArg (fun f : Δ[0] ⟶ S => f.app _ ((stdSimplex.isTerminalObj₀.from _).app _
      (Star.centre n))) (Star.centre_desc _ _ h)).trans (SSet.const_app_vertex _ _)
  · rw [← (e i).tgt_eq, ← hw i, ← δ_naturality_apply, (Star.rayEdge i).tgt_eq]

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- A monoidal ∞-category over an ∞-operad is a coCartesian fibration. -/
theorem isCoCartesianFibration (h : IsOMonoidal pO p) : IsCoCartesianFibration p :=
  ⟨⟨h.cocartesian.1⟩, fun z g hg => by
    obtain ⟨e, he₁, he, hec⟩ := h.cocartesian.2 z g hg
    exact ⟨e, he₁, he, (isCocartesianEdge_iff _ _).1 hec⟩⟩

variable {n : ℕ} {x : O _⦋0⦌} {X : Fin n → O _⦋0⦌} {ρ : Fin n → O _⦋1⦌} (h : IsOMonoidal pO p)
  (hx : pO.app _ x = finStarVertex n) (hρ : ∀ i, IsInertOver pO (ρ i) ∧
    O.δ 1 (ρ i) = x ∧ O.δ 0 (ρ i) = X i ∧ pO.app _ (ρ i) = finStarEdge (FinPointed.proj n i))

/-- An inert edge over a projection, with its ends. -/
abbrev leg (i : Fin n) : Edge x (X i) :=
  Edge.mk (ρ i) (hρ i).2.1 (hρ i).2.2.1

include h hx hρ

/-- Objects of the fibres over the `X i` are the ends of coCartesian edges out of one object of the
fibre over `x`. -/
theorem exists_isCoCartesianEdge (c : Fin n → C _⦋0⦌) (hc : ∀ i, p.app _ (c i) = X i) :
    ∃ (z : C _⦋0⦌) (e : Fin n → C _⦋1⦌), p.app _ z = x ∧ ∀ i, C.δ 1 (e i) = z ∧
      C.δ 0 (e i) = c i ∧ p.app _ (e i) = ρ i ∧ IsCoCartesianEdge p (e i) := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO h.operad.1
  have hX (i) : pO.app _ (X i) = finStarVertex 1 := by
    rw [← (hρ i).2.2.1, δ_naturality_apply, (hρ i).2.2.2]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  obtain ⟨z, e, hz, he⟩ := h.totalOperad.2.2.2 n c fun i => by
    rw [NatTrans.comp_app_apply, hc, hX]
  have hpe (i) : pO.app _ (p.app _ (e i)) = pO.app _ (ρ i) :=
    (he i).2.2.1.trans (hρ i).2.2.2.symm
  -- the comparison of the images of these edges with the edges `ρ i`
  obtain ⟨u, hu₁, hu₀, hu, hT⟩ := FoundationalLemmas.InfinityOperad.exists_edge_of_components
    (p := pO) (e := ρ) (y := p.app _ z)
    (h.operad.2.2.1 n x ρ hx fun i => ⟨(hρ i).2.1, (hρ i).2.2.2, (hρ i).1.2⟩)
    (fun i => (hρ i).2.1) (finPointedNerve.σ 0 (finStarVertex n))
    ((δ_comp_σ_succ_apply 0 _).trans hz.symm) ((δ_comp_σ_self_apply 0 _).trans hx.symm)
    (fun i => p.app _ (e i)) (fun i => by rw [← δ_naturality_apply, (he i).1])
    (fun i => by rw [← δ_naturality_apply, (he i).2.1, hc, (hρ i).2.2.1])
    (fun i => finPointedNerve.σ 0 (pO.app _ (ρ i))) (fun i => by
      refine (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans ?_
      rw [← δ_naturality_apply]
      exact congrArg (finPointedNerve.σ 0) ((congrArg (pO.app _) (hρ i).2.1).trans hx))
    (fun i => δ_comp_σ_self_apply 0 _) fun i => (δ_comp_σ_succ_apply 0 _).trans (hpe i).symm
  have hp : InnerFibration p := ⟨h.cocartesian.1⟩
  have hec (i) : IsCoCartesianEdge p (e i) := by
    have hi : IsInertOver (p ≫ pO) (e i) := ⟨by
      rw [(he i).2.2.1, ← (hρ i).2.2.2]
      exact (hρ i).1.1, (he i).2.2.2⟩
    exact ((isCocartesianEdge_iff _ _).1 hi.2).of_comp hp
      ((isCocartesianEdge_iff _ _).1 (h.inert _ hi).2)
  obtain ⟨v, hv₁, hvu, hv⟩ := h.cocartesian.2 z u hu₁
  choose T hT₂ hT₀ hT₁ _ using hT
  choose σ hσ₂ hσ₁ hσ using fun i => ((isCocartesianEdge_iff _ _).1 hv).exists_two_simplex (e i)
    ((he i).1.trans hv₁.symm) (T i) ((hT₂ i).trans hvu.symm) (hT₁ i)
  refine ⟨C.δ 0 v, fun i => C.δ 0 (σ i), by rw [δ_naturality_apply, hvu, hu₀],
    fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← hσ₂ i]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) _).symm
  · rw [← (he i).2.1, ← hσ₁ i]
    exact δ_comp_δ_self_apply (i := (0 : Fin 2)) _
  · rw [δ_naturality_apply, hσ, hT₀]
  · exact IsCoCartesianEdge.second_of_triangle hp (σ i)
      (by rw [hσ₂]; exact (isCocartesianEdge_iff _ _).1 hv) (by rw [hσ₁]; exact hec i)

/-- CoCartesian edges over the `ρ i` out of one object exhibit it as a product relative to `p`. -/
theorem isRelativeProduct (z : C _⦋0⦌) (e : Fin n → C _⦋1⦌) (hz : p.app _ z = x)
    (he : ∀ i, C.δ 1 (e i) = z ∧ p.app _ (e i) = ρ i ∧ IsCoCartesianEdge p (e i)) :
    IsRelativeProduct p z e := by
  have hp : InnerFibration p := ⟨h.cocartesian.1⟩
  refine isRelativeProduct_of_comp (q := pO)
    (h.totalOperad.2.2.1 n z e ?_ fun i => ⟨(he i).1, ?_, ?_⟩) ?_
  · rw [NatTrans.comp_app_apply, hz, hx]
  · rw [NatTrans.comp_app_apply, (he i).2.1, (hρ i).2.2.2]
  · exact (isCocartesianEdge_iff _ _).2 ((he i).2.2.comp_of_app (by
      rw [(he i).2.1]
      exact (isCocartesianEdge_iff _ _).1 (hρ i).1.2))
  · rw [hz, funext fun i => (he i).2.1]
    exact h.operad.2.2.1 n x ρ hx fun i => ⟨(hρ i).2.1, (hρ i).2.2.2, (hρ i).1.2⟩

/-- **The fibre over `x` is the product of the fibres over the `X i`**, by functors associated to
the edges `ρ i`. -/
theorem exists_isEquivalence_pi_lift :
    ∃ F : ∀ i, (fibre p x : SSet.{u}) ⟶ fibre p (X i),
      (∀ i, IsAssociatedFunctor p (leg hρ i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO h.operad.1
  have hp := isCoCartesianFibration h
  obtain ⟨w, hwx, hwX, hwρ⟩ := exists_star (leg hρ)
  refine Checks.RelativeProductStars.exists_isEquivalence_pi_lift hp
    (Checks.RelativeProductStars.trivialFibrations_evalLeaves (w := w) hp.1 (fun c hc => ?_)
      fun z e hz he => ?_) (leg hρ) hwx hwX hwρ
  · obtain ⟨z, e, hz, he⟩ := exists_isCoCartesianEdge h hx hρ c fun i => (hc i).trans (hwX i)
    exact ⟨z, e, hz.trans hwx.symm, fun i => ⟨(he i).1, (he i).2.1,
      (he i).2.2.1.trans (hwρ i).symm, (he i).2.2.2⟩⟩
  · exact isRelativeProduct h hx hρ z e (hz.trans hwx) fun i =>
      ⟨(he i).1, (he i).2.1.trans (hwρ i), (he i).2.2⟩

end ComplementaryLemmas.TensorFunctor
