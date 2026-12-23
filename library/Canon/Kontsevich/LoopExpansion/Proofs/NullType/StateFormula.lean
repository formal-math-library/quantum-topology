/-
Null type: the framed links of the states of null claspers and their surgeries.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.OffCoreValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.StateBalance
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.StateFraming

/-!
# The links of the states and their surgeries

For disjoint null claspers off a knot there are frames, one numbering and one family of framings
such that, for every subfamily, the knot and the cores of its state form a framed link in which
the knot is balanced, the matrix of the cores is non-singular, and the surgery on the cores turns
the knot into any given result in the sphere of surgery on the subfamily.

## Main results

* `SkeinStructure.NullType.exists_stateLinks`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Clasper

namespace SkeinStructure.NullType

/-- **The links of the states and their surgeries.**  The component `0` is the knot, with framing
and linking numbers with the cores zero; the cores are numbered by `stateEnum` and framed by one
`f`, the framings of the solid tori. -/
theorem exists_stateLinks {N : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Fin N → GraphClasper (Manifold.sphereOrientation 3) K.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsNullClasper K)
    (hd : Pairwise fun i i' => Disjoint (G i).carrier (G i').carrier) :
    ∃ (U : Fin N → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (node : Fin N → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (leaf : Fin N → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (twist : Fin N → Fin 3 → Bool) (f : Fin (6 * N) → ℤ)
      (L : Finset (Fin N) →
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (6 * N + 1)),
      (∀ i, IsOpen (U i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i t, K 0 t ∉ U i) ∧
      (∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i)) ∧
      (∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i) ∧
      (∀ a, (stateEnum N a).2.2 = false → f a = 0) ∧
      (∀ J, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf J)) ∧
      ∀ J, IsCoreLink (stateTubes node leaf J) (stateEnum N) f K (L J) ∧
        (L J).framing 0 = 0 ∧
        (∀ a : Fin (6 * N), (L J).toLink.sphereLinkingNumber 0 a.succ = 0) ∧
        IsBalanced (L J) ∧ (coreMatrix (L J)).det ≠ 0 ∧
        IsOffCores (stateTubes node leaf J) K ∧
        (∀ (a : Fin (6 * N))
          (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (w : ℂ),
          0 < ‖w‖ → ‖w‖ < 1 → (∀ t, P 0 t = stateTubes node leaf J (stateEnum N a) (t, 0)) →
          (∀ t, P 1 t = stateTubes node leaf J (stateEnum N a) (t, w)) →
          P.sphereLinkingNumber 0 1 = f a) ∧
        ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          IsNullSurgeryResult K G J (Manifold.sphereOrientation 3) K' →
          ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
              sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (ν : Fin N × Fin 3 × Bool → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
            IsFramedSurgery (Manifold.sphereOrientation 3) (stateTubes node leaf J)
                (Manifold.sphereOrientation 3) g ν ∧
              (∀ t, K₁ 0 t = g (K 0 t)) ∧ K₁.IsotopicB K' := by
  obtain ⟨U, node, leaf, twist, hUo, hU, hK, hF, hn, hlk, hT, hsurg⟩ := exists_states hG hd
  obtain ⟨f, hf0, hf⟩ := exists_stateFraming hF hT
  choose L hLfr hL0 hLcore using fun J => exists_coreLink (hT J) (stateEnum N)
    (isOffCores_stateTubes hn hK J) (Fin.cases 0 fun a => f (stateEnum N a))
  have hfr0 : ∀ J, (L J).framing 0 = 0 := fun J => by simp [hLfr J]
  have hfrs : ∀ J (a : Fin (6 * N)), (L J).framing a.succ = f (stateEnum N a) := fun J a => by
    simp [hLfr J]
  refine ⟨U, node, leaf, twist, fun a => f (stateEnum N a), L, hUo, hU, hK, hF, hn,
    fun a ha => hf0 _ ha, hT, fun J => ⟨⟨hL0 J, hLcore J, hfrs J⟩, hfr0 J,
      sphereLinkingNumber_stateCores_eq_zero hF hn hK hlk (hL0 J) (hLcore J),
      isBalanced_stateCores hF hn hK hlk (hL0 J) (hLcore J) (hfr0 J),
      (isUnit_det_coreMatrix_stateCores hF hU hn (hLcore J)
        fun a ha => (hfrs J a).trans (hf0 _ ha)).ne_zero,
      isOffCores_stateTubes hn hK J, fun a P w => hf J _ P w, hsurg J⟩⟩

end SkeinStructure.NullType

end
