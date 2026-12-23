/-
Embedded members carried to thin copies in a common parametrisation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Block
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Supported

/-!
# Placing the members

Members are embedded in a manifold inside disjoint parametrised parts, which contain their upright
segments, and a diffeomorphism carries the germs of the parametrisations at the holed rectangles
to translates of one map into another manifold.  Then for every small proportion a diffeomorphism
carries the members to their thinnings in that map.

## Main results

* `FieldTheoryResults.Orbifold.eventually_exists_placement`: the diffeomorphism, for small proportions.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- **The members are placed.**  The germs at the holed rectangles are carried by `Φ₀` to the
translates by `shift` of the map `b`. -/
theorem eventually_exists_placement {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I M'} {J : Type*} [Finite J] {N : J → Type*}
    [∀ j, TopologicalSpace (N j)] [∀ j, CompactSpace (N j)]
        {ι : ∀ j, N j → EuclideanSpace ℝ (Fin 3)}
    (hι : ∀ j, Continuous (ι j)) {e : J → EuclideanSpace ℝ (Fin 3) → M}
        {V : J → Set (EuclideanSpace ℝ (Fin 3))} (hV : ∀ j, IsOpen (V j))
    (hseg : ∀ j w, ∀ s ∈ Icc (0 : ℝ) 1, scaleNormal s (ι j w) ∈ V j)
    (hinj : ∀ j, InjOn (e j) (V j))
    (he : ∀ j, ∀ x ∈ V j, IsLocalDiffeomorphAt (𝓡 3) I ∞ (e j) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (e j) x)
    (hdisj : Pairwise fun j k => Disjoint (e j '' V j) (e k '' V k))
    {i : ∀ j, N j → M} (hi : ∀ j w, e j (ι j w) = i j w) {m : J → ℕ}
    (hshadow : ∀ j w, scaleNormal 0 (ι j w) ∈ holedRect (m j))
    (Φ₀ : M ≃ₘ^∞⟮I, I⟯ M') (hΦ₀ : o.Preserves o' Φ₀) (b : EuclideanSpace ℝ (Fin 3) → M')
        (shift : J → EuclideanSpace ℝ (Fin 3))
    (hgerm : ∀ j, ∀ᶠ x in 𝓝ˢ (holedRect (m j)), Φ₀ (e j x) = b (shift j + x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M', o.Preserves o' Φ ∧
      ∀ j w, Φ (i j w) = b (shift j + scaleNormal ε (ι j w)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M' := IsManifold.of_le (n := ∞) (by simp)
  have hsmall : ∀ j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w,
      Φ₀ (e j (scaleNormal ε (ι j w))) = b (shift j + scaleNormal ε (ι j w)) := fun j => by
    obtain ⟨U, hUo, hU, hUeq⟩ := (eventually_nhdsSet_iff_exists).1 (hgerm j)
    have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w ∈ (univ : Set (N j)), scaleNormal ε (ι j w) ∈ U :=
      isCompact_univ.eventually_forall_of_forall_eventually fun w _ =>
        ((hUo.preimage (continuous_scaleNormal.comp
          (continuous_fst.prodMk ((hι j).comp continuous_snd)))).mem_nhds
            (x := ((0 : ℝ), w)) (hU (hshadow j w)))
    exact h.mono fun ε hε w => hUeq _ (hε w (mem_univ w))
  filter_upwards [(eventually_all.2 hsmall).filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε hε1
  obtain ⟨Ψ, hΨo, -, hΨ⟩ := exists_placeMembers o hι hV hseg hinj he hdisj hi hε1.1 hε1.2
  refine ⟨Ψ.trans Φ₀, fun y => (hΦ₀ (Ψ y)).comp (hΨo y)
    (Φ₀.contMDiff.mdifferentiable (by simp) _) (Ψ.contMDiff.mdifferentiable (by simp) _),
    fun j w => ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, show Ψ (i j w) = e j (scaleNormal ε (ι j w)) from
    congrFun (hΨ j) w]
  exact hε j w

end FieldTheoryResults.Orbifold

end
