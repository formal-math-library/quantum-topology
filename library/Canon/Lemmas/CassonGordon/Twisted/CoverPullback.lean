/-
Covers of cohomologous cocycles and pull-backs of covers.
-/
import Canon.Lemmas.CassonGordon.Twisted.LiftOrientation

/-!
# Change of the cocycle and of the base of a cover

A cover of a cocycle is a cover of every cocycle differing from it by the increase of a function
on the points, with the same sums of lifts, and over an embedded subspace it restricts to a cover
of the pulled back cocycle, the sums of lifts being those in the whole cover.

## Main definitions

* `Knot.CassonGordon.pullbackProj`: the projection of the restricted cover.

## Main results

* `Knot.CassonGordon.IsCocycleCover.shift`, `Knot.CassonGordon.IsCocycleCover.comap`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology

noncomputable section

namespace Knot.CassonGordon

variable {X E W : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace W] {G : Type}
  [AddCommGroup G] {a a' : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- A cover of a cocycle covers the cocycles differing by the increase of a function. -/
theorem IsCocycleCover.shift (hp : IsCocycleCover a p b) (κ : X → G)
    (ha : ∀ e, a' e = a e + (κ (toMap e (stdSimplex.vertex 1)) -
      κ (toMap e (stdSimplex.vertex 0)))) :
    IsCocycleCover a' p fun e => b e + κ (p e) where
  edge e := by
    rw [ha, ← hp.edge e, toMap_singularSimplexMap]
    simp only [ContinuousMap.comp_apply]
    abel
  lift n σ g := by
    obtain ⟨τ, ⟨hτ, hτg⟩, hu⟩ := hp.lift n σ (g - κ (toMap σ (stdSimplex.vertex 0)))
    have hv : ∀ ρ, singularSimplexMap n p ρ = σ →
        κ (p (toMap ρ (stdSimplex.vertex 0))) = κ (toMap σ (stdSimplex.vertex 0)) := fun ρ hρ => by
      rw [← hρ, toMap_singularSimplexMap]
      rfl
    refine ⟨τ, ⟨hτ, show b _ + κ _ = g by rw [hv τ hτ, hτg, sub_add_cancel]⟩, fun ρ hρ => ?_⟩
    exact hu ρ ⟨hρ.1, by rw [← hv ρ hρ.1]; exact eq_sub_of_add_eq hρ.2⟩

/-- The sums of lifts do not see the shift. -/
theorem IsCocycleCover.liftChain_shift [Fintype G] (hp : IsCocycleCover a p b) (κ : X → G)
    (ha : ∀ e, a' e = a e + (κ (toMap e (stdSimplex.vertex 1)) -
      κ (toMap e (stdSimplex.vertex 0)))) {n : ℕ} (c : singularChain X n) :
    (hp.shift κ ha).liftChain n c = hp.liftChain n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single σ j =>
    simp only [IsCocycleCover.liftChain_single]
    refine congrArg (j • ·) (Fintype.sum_equiv
      (Equiv.subRight (κ (toMap σ (stdSimplex.vertex 0)))) _ _ fun g => ?_)
    obtain ⟨h1, h2⟩ := (hp.shift κ ha).liftSimplex_spec σ g
    refine congrArg (Finsupp.single · 1) ((hp.lift n σ _).choose_spec.2 _ ⟨h1, ?_⟩)
    show b _ = g - κ (toMap σ (stdSimplex.vertex 0))
    refine eq_sub_of_add_eq (Eq.trans ?_ h2)
    show _ + _ = b _ + κ (p _)
    refine congrArg (b _ + κ ·) ?_
    exact (congrArg (fun q => toMap q (stdSimplex.vertex 0)) h1).symm

/-- The projection to an embedded subspace of its preimage in a cover. -/
def pullbackProj (p : C(E, X)) {k : C(W, X)} (hk : IsEmbedding k) :
    C(p ⁻¹' Set.range k, W) :=
  (hk.toHomeomorph.symm : C(Set.range k, W)).comp
    ⟨(Set.range k).restrictPreimage p, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The projection lies over the embedding. -/
theorem apply_pullbackProj (p : C(E, X)) {k : C(W, X)} (hk : IsEmbedding k)
    (e : p ⁻¹' Set.range k) : k (pullbackProj p hk e) = p e :=
  congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply ⟨p e, e.2⟩)

/-- The projection of the preimage of an embedded subspace is a covering map. -/
theorem isCoveringMap_pullbackProj (hc : IsCoveringMap p) {k : C(W, X)} (hk : IsEmbedding k) :
    IsCoveringMap (pullbackProj p hk) :=
  (hc.restrictPreimage (Set.range k)).homeomorph_comp hk.toHomeomorph.symm

/-- **The restriction of a cover to an embedded subspace.** -/
theorem IsCocycleCover.comap (hp : IsCocycleCover a p b) {k : C(W, X)} (hk : IsEmbedding k) :
    IsCocycleCover (fun e => a (singularSimplexMap 1 k e)) (pullbackProj p hk) (fun e => b e) where
  edge e := by
    refine Eq.trans ?_ (hp.edge (singularSimplexMap 1 (subsetInclusion (p ⁻¹' Set.range k)) e))
    refine congrArg (b _ + a ·) (ext_toMap fun t => ?_)
    simp only [toMap_singularSimplexMap]
    exact apply_pullbackProj p hk _
  lift n σ g := by
    obtain ⟨τ, ⟨hτ, hτg⟩, hu⟩ := hp.lift n (singularSimplexMap n k σ) g
    have hmem : ∀ t, toMap τ t ∈ p ⁻¹' Set.range k := fun t =>
      ⟨toMap σ t, (congrArg (fun q => toMap q t) hτ).symm⟩
    refine ⟨restrictSimplex τ hmem, ⟨ext_toMap fun t => hk.injective ?_, ?_⟩, fun ρ hρ => ?_⟩
    · refine (apply_pullbackProj p hk _).trans ?_
      exact (congrArg p (toMap_restrictSimplex τ hmem t)).trans (congrArg (fun q => toMap q t) hτ)
    · rw [← hτg]
      exact congrArg b (toMap_restrictSimplex τ hmem _)
    · have h := hu (singularSimplexMap n (subsetInclusion (p ⁻¹' Set.range k)) ρ)
        ⟨ext_toMap fun t => ?_, hρ.2⟩
      · subst h
        exact ext_toMap fun t => Subtype.ext (toMap_restrictSimplex _ hmem t).symm
      · rw [← hρ.1]
        simp only [toMap_singularSimplexMap]
        exact (apply_pullbackProj p hk _).symm

/-- The sums of lifts in the restricted cover are those in the whole cover. -/
theorem IsCocycleCover.liftChain_comap [Fintype G] (hp : IsCocycleCover a p b) {k : C(W, X)}
    (hk : IsEmbedding k) {n : ℕ} (c : singularChain W n) :
    hp.liftChain n (singularChainPush n k c) =
      singularChainPush n (subsetInclusion (p ⁻¹' Set.range k))
        ((hp.comap hk).liftChain n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single σ j =>
    rw [show (Finsupp.single σ j : singularChain W n) = j • Finsupp.single σ 1 by simp]
    simp only [map_zsmul, singularChainPush_single, IsCocycleCover.liftChain_single, one_smul,
      map_sum]
    refine congrArg (j • ·) (Finset.sum_congr rfl fun g _ => congrArg (Finsupp.single · 1) ?_)
    obtain ⟨h1, h2⟩ := (hp.comap hk).liftSimplex_spec σ g
    refine ((hp.lift n _ g).choose_spec.2
      (singularSimplexMap n (subsetInclusion (p ⁻¹' Set.range k))
        ((hp.comap hk).liftSimplex σ g)) ⟨ext_toMap fun t => ?_, h2⟩).symm
    conv_rhs => rw [← h1]
    simp only [toMap_singularSimplexMap]
    exact (apply_pullbackProj p hk _).symm

end Knot.CassonGordon
