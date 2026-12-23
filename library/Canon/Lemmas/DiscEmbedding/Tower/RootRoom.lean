/-
Rooms in the child handles of a block from a model of two blocks.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.TowerDiscs

/-!
# The model of a block is compact

The union of the collar and the stages which an embedding of the root of a skyscraper tree has for
its domain is compact.

## Main results

* `DiscEmbedding.isCompact_blockDom`: compactness.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

noncomputable section

variable {C : Type*} {C' : C → Type*} {R T t : ℝ} {F : C → ℂ × ℂ → ℂ × ℂ}
  {g : C → C(SolidTorus ℂ, SolidTorus ℂ)} {F' : ∀ c, C' c → ℂ × ℂ → ℂ × ℂ}
  {g' : ∀ c, C' c → C(SolidTorus ℂ, SolidTorus ℂ)}

/-- The model of long child handles is compact. -/
theorem isCompact_blockDom [Finite C] (hR : 0 < R) (hF : ∀ c, IsHandleMap (F c) (g c)) :
    IsCompact (blockDom R T F) :=
  (((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) T)).of_isClosed_subset
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))
    fun _ hz => ⟨mem_closedBall_zero_iff.2 hz.1, mem_closedBall_zero_iff.2 hz.2⟩).diff
      (isOpen_iUnion fun c => ((hF c).isLong hR).isOpen)

namespace RootPiece

variable {k : ℕ} {P : RootPiece k} {D : P.block.Child → Type*}
  {G : ∀ c, D c → ℂ × ℂ → ℂ × ℂ} {h : ∀ c, D c → C(SolidTorus ℂ, SolidTorus ℂ)}

end RootPiece

end

end DiscEmbedding
