/-
The signature invariants of a character that extends over the cover of a disc exterior vanish.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceExteriorPair
import Canon.Lemmas.CassonGordon.SliceExterior.CharacterExtension
import Canon.Lemmas.CassonGordon.SliceExterior.RootKernel
import Canon.Lemmas.CassonGordon.SliceExterior.VanishingSignature
import Canon.Lemmas.CassonGordon.Uniqueness.ChangeOfOrder
import Canon.Lemmas.CassonGordon.Uniqueness.Main

/-!
# Vanishing of signature invariants from a root cover

Let the zero surgery of a branched cover of prime power degree be the boundary of a root cover
`W` of a homology circle, the meridian going to a generator by the root.  A character of prime
power order killing the classes of the complement that die in `W` extends over `W` after an
inclusion of cyclic groups, so `W` is a bounding pair of the larger character with vanishing
invariant; by uniqueness all invariants of the character vanish.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.signature_eq_zero_of_rootCover`.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Metric Function
open Knot.IsZeroSurgeryOfLift (chainClass chainImage)
open SingularHomology (integralH1)

noncomputable section

namespace Knot.IsSmoothCyclicBranchedCover

/-- **The signature invariants of a character extending over a root cover of a homology circle
bounded by the surgery vanish.** -/
theorem signature_eq_zero_of_rootCover {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
    (hN : IsLiftMeridian K o p oN f μ)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : ∀ x : X, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
    {u : C(X, Circle)} (hu : Bijective (integralH1.map u))
    (hX₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W)
    {q : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (q w))
    (hW : Bijective fun w => (⟨(q w, v w), hv w⟩ : {y : X × Circle // y.2 ^ n = u y.1}))
    (g : C(N, W)) (hgi : Injective g) (hgr : Set.range g = (𝓡∂ 4).boundary W)
    (d₀ : integralH1 Circle ≃+ ℤ) (hμ : d₀ (integralH1.map (v.comp g) μ) = 1)
    (χ : integralH1 M →+ ZMod m)
    (hker : ∀ x : integralH1 ↥((p ⁻¹' K.carrier)ᶜ), integralH1.map (g.comp f) x = 0 →
      χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ x) = 0)
    (ζ₀ : Circle) (σ : ℚ) (hσ : IsCassonGordonSignature K o p χ ζ₀ σ) : σ = 0 := by
  obtain ⟨l, α, hl, hα, rfl⟩ := (isPrimePow_nat_iff m).1 hm
  have : NeZero l := ⟨hl.ne_zero⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  have := CassonGordon.pathConnectedSpace_rootCover hv hW hu.2
  have := CassonGordon.finite_integralH1_of_convexModel
    (CassonGordon.convexModel_of_isLocalHomeomorph hX
      (CassonGordon.isCoveringMap_rootProjection hv hW).isLocalHomeomorph)
  let incl : C(↥((p ⁻¹' K.carrier)ᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let e : integralH1 W →+ ℤ := d₀.toAddMonoidHom.comp (integralH1.map v).toAddMonoidHom
  obtain ⟨γ, ι, a, hι, ha, hdeg, hval⟩ := CassonGordon.exists_cocycle_extension (g.comp f) e
    (χ.comp (integralH1.map incl).toAddMonoidHom) hker
  have hm' : IsPrimePow (l ^ (α + γ)) := hl.isPrimePow.pow (Nat.add_pos_left hα γ).ne'
  let d : integralH1 N →+ ℤ := e.comp (integralH1.map g).toAddMonoidHom
  obtain ⟨oW', z, hpair⟩ := hc.exists_boundingPair_of_boundary (χ := ι.comp χ) (pow_pos hl.pos _)
    hN oW g hgi hgr ha d
    ((congrArg d₀ (integralH1.map_comp_apply v g μ).symm).trans hμ) fun c hc' => by
      refine (hval c hc').trans (Prod.ext ?_ ?_)
      · exact congrArg (fun x => ι (χ x)) (CassonGordon.map_chainClass_eq incl hc')
      · change e (chainClass (chainImage (g.comp f) c)) =
          e (integralH1.map g (chainClass (chainImage f c)))
        rw [← CassonGordon.map_chainClass_eq (g.comp f) hc', integralH1.map_comp_apply,
          CassonGordon.map_chainClass_eq f hc']
  have h0 := hpair.isCassonGordonSignature_zero_of_rootCover hc hn hm' hX hu hX₂ hv hW d₀
    (fun c hc' => hdeg c hc') ζ₀
  have h1 := hσ.comp_inclusion (pow_ne_zero γ hl.ne_zero)
    (show l ^ (α + γ) = l ^ γ * l ^ α by rw [pow_add, mul_comm]) ι hι
  exact IsCassonGordonSignature.unique hn hc h1 h0

end Knot.IsSmoothCyclicBranchedCover
