/-
No closed model, smooth off a set with disjoint translates.
-/
import Canon.Lemmas.CassonGordon.Obstruction.SquareModel
import Canon.Lemmas.CassonGordon.Signature.FreeCover
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The closed model of a slice twist knot

A closed oriented 4-manifold with a free action of a cyclic group of order `p ^ (a + 1)`, smooth
off a closed set with disjoint translates, is cut into the translates of a quotient of the square
of the Fermat surface of degree `d²`, off neighbourhoods of its fixed points, and equivariant
copies of a cover whose primitive signature is bounded wherever it is embedded.  All weights see
one signature, and so this is impossible.

## Main results

* `Knot.CassonGordon.exists_injective_circle_char`: a finite cyclic group embeds in the circle.
* `Knot.CassonGordon.false_of_smoothModel`.
-/

open Set Function Pointwise AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon

/-- A finite cyclic group embeds in the circle. -/
theorem exists_injective_circle_char (G : Type*) [Group G] [Finite G] [hG : IsCyclic G] :
    ∃ χ : G →* Circle, Injective χ :=
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  ⟨(ZMod.toCircle (N := Nat.card G)).toMonoidHom.comp (zmodCyclicMulEquiv hG).symm.toMonoidHom,
    fun _ _ h => (zmodCyclicMulEquiv hG).symm.injective
      (Multiplicative.toAdd.injective (ZMod.injective_toCircle h))⟩

/-- **No closed model smooth off a set with disjoint translates.** -/
theorem false_of_smoothModel {d p a : ℕ} [NeZero (d ^ 2)] [Fact (1 < d ^ 2)] (hd : Odd d)
    (hd₅ : 5 ≤ d) (hp : p.Prime) (hpd : p ∣ d) {G : Type} [CommGroup G] [Fintype G] [IsCyclic G]
    (hcard : Fintype.card G = p ^ (a + 1)) {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    -- the smooth part
    {C UC : Set X} (hC : IsClosed C) (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [MulAction G M]
    (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : M → M)) {e : M → X}
    (he : Topology.IsOpenEmbedding e) (heq : ∀ (g : G) (y : M), e (g • y) = g • e y)
    (hrange : range e = Cᶜ)
    -- the free part
    {k₀ : G} (hk₀ : orderOf k₀ = p) {W : Set (SquareSurface (d ^ 2) 2)} {π : C(↥W, X)}
    (hπ : _root_.CassonGordon.IsOrbitMap W π
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (d ^ 2)))))
    (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O)
      SquareSurface.chainOrientation)
    (hW : ∀ x ∈ W, Multiplicative.ofAdd (1 : ZMod (d ^ 2)) • x ∈ W)
    (hWstar : ∀ x ∉ W, ∃ i l : ZMod (d ^ 2),
      x ∈ (CyclicSurface.star 2 i ×ˢ CyclicSurface.star 2 l : Set (SquareSurface (d ^ 2) 2)))
    (hπγ : ∀ (x : ↥W) (h : Multiplicative.ofAdd (1 : ZMod (d ^ 2)) • (x : SquareSurface (d ^ 2) 2) ∈ W),
      π ⟨_, h⟩ = k₀ • π x)
    (hdisj : ∀ g ∉ Subgroup.zpowers k₀, Disjoint (range π) (g • range π))
    -- the copies of the cover
    {B Y : Type} [TopologicalSpace B] [MulAction G B] [TopologicalSpace Y] [T2Space Y]
    [Subsingleton (singularCohomologyB ℚ Y ℚ 2)] {q : C(B, Y)} (hq : IsLocalHomeomorph q)
    (hqs : Surjective q) (hqf : ∀ x y : B, q x = q y ↔ ∃ g : G, g • y = x)
    {j : ZMod (d ^ 2) × ZMod (d ^ 2) → C(B, X)} (hj : ∀ i, Topology.IsOpenEmbedding (j i))
    (hje : ∀ i (g : G) (x : B), j i (g • x) = g • j i x)
    (hjd : Pairwise (onFun Disjoint fun i => range (j i)))
    (hUj : ∀ i, Disjoint (⋃ g : G, g • range π) (range (j i)))
    (hprim : ∀ (ι : C(B, X)), Topology.IsOpenEmbedding ι →
      (∀ (g : G) (x : B), ι (g • x) = g • ι x) → ∀ g : G, orderOf g = p ^ (a + 1) →
      ((Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range ι) 2 ⊓
        _root_.CassonGordon.primitivePart (p ^ (a + 1)) (cohomologyRep G X 2 g))).natAbs ≤
          (p ^ (a + 1)).totient)
    -- the seam
    {S : Set X} (hS : IsOpen S) (hcov : (⋃ g : G, g • range π) ∪ (⋃ i, range (j i)) ∪ S = univ)
    (hext : ∀ b ∈ singularCocyclesB ℚ X ℚ 2, b ∈ coboundariesOn (⋃ g : G, g • range π) 2 →
      b ∈ coboundariesOn (⋃ i, range (j i)) 2 → b ∈ coboundariesOn S 2) : False := by
  obtain ⟨χ, hχ⟩ := exists_injective_circle_char G
  exact false_of_squareModel hd hd₅ hp hpd hcard hO hg hfree
    (fun w hu hw => Oriented.card_mul_signatureOn_weighted_of_free hχ hO hg hfree hC hCinv hUC
      hUCdisj hCUC hsm he heq hrange hu hw)
    hk₀ hπ hor hW (SquareSurface.classesIn_eq_top_of_cover 1 hWstar) hπγ hdisj hq hqs hqf hj hje
    hjd hUj (fun g i hg' => hprim (j i) (hj i) (hje i) g hg') hS hcov hext

end Knot.CassonGordon
