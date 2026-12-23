/-
Null type: the knot is balanced over every state, and the states are unimodular.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideFraming
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.StateLinking

/-!
# The balance of the knot over a state

In the framed link formed by the knot and the cores of a state of null claspers the knot links no
core, so it is balanced when its framing is zero; the linking matrix of the cores is unimodular.

## Main results

* `SkeinStructure.NullType.sphereLinkingNumber_stateCores_eq_zero`.
* `SkeinStructure.NullType.isBalanced_stateCores`.
* `SkeinStructure.NullType.isUnit_det_coreMatrix_stateCores`.
-/

noncomputable section

open scoped Manifold
open Metric Clasper

namespace SkeinStructure.NullType

/-- The unit 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ} {γ : Set S3} {U : Fin m → Set S3} {node : Fin m → ℝ × ℂ → S3}
  {leaf : Fin m → Fin 3 → ℝ × ℂ → S3} {twist : Fin m → Fin 3 → Bool}
  {K : Knot.Link (𝓡 3) S3 1} {S : Finset (Fin m)} {e : Fin n ≃ Fin m × Fin 3 × Bool}
  {L : Knot.IntFramedLink (𝓡 3) S3 (n + 1)}

/-- The matrix of the cores is the linking matrix of their sublink. -/
theorem coreMatrix_eq_linkingMatrix (L : Knot.IntFramedLink (𝓡 3) S3 (n + 1)) :
    coreMatrix L =
      (L.toLink.sublink (Fin.succEmb n)).linkingMatrix fun a => L.framing a.succ := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · rw [coreMatrix_apply_self]
    simp [Knot.Link.linkingMatrix]
  · rw [coreMatrix_apply_of_ne L h]
    simp [Knot.Link.linkingMatrix, h, Knot.Link.sphereLinkingNumber_sublink]

/-- **The knot links no core of a state.** -/
theorem sphereLinkingNumber_stateCores_eq_zero
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hK : ∀ i t, K 0 t ∉ U i)
    (hlk : ∀ i k (M : Knot.Link (𝓡 3) S3 2), (∀ t, M 0 t = K 0 t) →
      (∀ t, M 1 t = leaf i k (stdTube (t, 0))) → M.sphereLinkingNumber 0 1 = 0)
    (hknot : L.toLink 0 = K 0)
    (hcore : ∀ a t, L.toLink a.succ t = stateTubes node leaf S (e a) (t, 0)) (a : Fin n) :
    L.toLink.sphereLinkingNumber 0 a.succ = 0 := by
  set M := L.toLink.sublink (pairEmb (Fin.succ_ne_zero a).symm)
  have h0 : ∀ t, M 0 t = K 0 t := fun t => congrFun hknot t
  have h1 : ∀ t, M 1 t = stateTubes node leaf S (e a) (t, 0) := fun t => hcore a t
  have key : M.sphereLinkingNumber 0 1 = 0 := by
    rcases hz : e a with ⟨i, k, _ | _⟩ <;> rw [hz] at h1
    · have h := sphereLinkingNumber_stateTubes_node_curve hF (fun i => (hn i).1) S i k
        (M.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding) h1 fun t hm => hK i t (h0 t ▸ hm)
      rwa [Knot.Link.sphereLinkingNumber_sublink, M.sphereLinkingNumber_symm] at h
    · exact hlk i k M h0 h1
  rw [Knot.Link.sphereLinkingNumber_sublink] at key
  exact key

/-- **The knot with framing zero is balanced over every state.** -/
theorem isBalanced_stateCores
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hK : ∀ i t, K 0 t ∉ U i)
    (hlk : ∀ i k (M : Knot.Link (𝓡 3) S3 2), (∀ t, M 0 t = K 0 t) →
      (∀ t, M 1 t = leaf i k (stdTube (t, 0))) → M.sphereLinkingNumber 0 1 = 0)
    (hknot : L.toLink 0 = K 0)
    (hcore : ∀ a t, L.toLink a.succ t = stateTubes node leaf S (e a) (t, 0))
    (h0 : L.framing 0 = 0) : IsBalanced L :=
  isBalanced_of_linking_eq_zero h0
    (sphereLinkingNumber_stateCores_eq_zero hF hn hK hlk hknot hcore)

/-- **The matrix of the cores of a state is unimodular.** -/
theorem isUnit_det_coreMatrix_stateCores
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hcore : ∀ a t, L.toLink a.succ t = stateTubes node leaf S (e a) (t, 0))
    (hf : ∀ a, (e a).2.2 = false → L.framing a.succ = 0) : IsUnit (coreMatrix L).det := by
  rw [coreMatrix_eq_linkingMatrix]
  exact isUnit_det_linkingMatrix_stateTubes hF hU hn S _ e hcore _ hf

end SkeinStructure.NullType

end
