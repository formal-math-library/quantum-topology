/-
The surgery of two rooted pictures at a node and of the edge into the node, in the coordinates of
the node, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeFields
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeStraight
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.RootedSlab.SlotRegions
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel

/-!
# The exchange at a node

The edge into a node is seen from the node, thin there.  The two pictures at the other slots,
turned and moved into the two layers and back by the inverse of the motion into the layers, come
after it; so the composite realises the surgery along all the tubes at the node.

## Main results

* `Clasper.IsSupportedExchange.congr_tubes`: only the open solid tori matter.
* `Clasper.RootedSlab.IsRootPicture.tube_cases`: where the tubes of a picture are.
* `Clasper.RootedSlab.exists_nodeExchange`: the exchange.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper

/-- A surgery realised within a set depends only on the open solid tori. -/
theorem IsSupportedExchange.congr_tubes {ι : Type*} {κ κ' ν : ι → ℝ × ℂ → ℝ × ℂ}
    {f : ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)} (h : IsSupportedExchange stdOr κ ν f S)
    (hκ : ∀ x t w, ‖w‖ < 1 → κ' x (t, w) = κ x (t, w)) :
    IsSupportedExchange stdOr κ' ν f S := by
  have hc : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ := by
    unfold GraphClasper.tubeCores
    exact iUnion_congr fun x => congrArg range (funext fun t => hκ x t 0 (by simp))
  exact ⟨h.exchange.congr_tube hκ, h.isCompact, hc ▸ h.isClosed_cores, h.apply_of_notMem,
    fun x t w hw => hκ x t w hw ▸ h.tube_mem x t w hw,
    fun x t w hw h0 => by rw [hc, hκ x t w hw]; exact h.tube_notMem_cores x t w hw h0⟩

namespace RootedSlab

open TreeSurgery

variable {A B : Type*} {a b : ℕ} {τA : A → ℝ × ℂ → ℝ × ℂ} {rA : A} {ZA : Set ℂ}
  {fA : ℝ × ℂ → ℝ × ℂ} {τB : B → ℝ × ℂ → ℝ × ℂ} {rB : B} {ZB : Set ℂ} {fB : ℝ × ℂ → ℝ × ℂ}

/-- An open solid torus of a rooted picture lies in the tube of the root or over the band in the
heights of the column. -/
theorem IsRootPicture.tube_cases (h : IsRootPicture a τA rA ZA fA) (x : A) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    τA x (t, w) ∈ tubeRegion ∨ |(τA x (t, w)).1| ≤ 95 / 100 ∧ (τA x (t, w)).2 ∈ band := by
  rcases eq_or_ne x rA with rfl | hx
  · rw [h.root]
    exact Or.inl (stdTube_mem_tubeRegion t (hw.le.trans (by norm_num)))
  · obtain ⟨ν, S, hS, hc⟩ := h.exchange
    exact Or.inr ⟨(hc (hS.tube_mem x t w hw)).1.le, h.branch x hx t w hw.le⟩

/-- Turned to the slot `k` of a node, what it carries there lies in its contents. -/
theorem slotDir_mul_mem_slotContent {k : Fin 3} (hk : k ≠ 0) {v : ℂ}
    (hv : ‖v - 1‖ ≤ 21 / 10 ∨ v ∈ band) : slotDir k * v ∈ slotContent := by
  refine Or.inr (mem_iUnion₂.2 ⟨k, ?_, v, hv.imp (fun h => mem_closedBall_iff_norm.2 h) id, rfl⟩)
  revert hk; revert k; decide

/-- The layers at a node are positive charts, also after the motion into them is undone. -/
theorem preserves_symm_slotShift (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (k : Fin 3)
    (c : ℝ) : stdOr.Preserves stdOr (ψ.invFun 1 ∘ slotLayer k c) :=
  fun p => Manifold.Orientation.PreservesAt.comp (ψ.symm.preservesAt stdOr 1 _)
    (smoothPosAt_slotShift k c p).preservesAt
    ((ψ.contMDiff_inv 1).mdifferentiable (by simp) _)
    ((smoothPosAt_slotShift k c p).1.differentiableAt (by simp)).mdifferentiableAt

/-- A map carried by a layer, undone the motion into the layers, is the conjugate of the map of
the layer. -/
theorem extend_symm_apply (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) {j : ℝ × ℂ → ℝ × ℂ}
    (hj : Injective j) (f : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) :
    ψ.toFun 1 (extend (ψ.invFun 1 ∘ j) ((ψ.invFun 1 ∘ j) ∘ f) id p) =
      extend j (j ∘ f) id (ψ.toFun 1 p) := by
  have hi : Injective (ψ.invFun 1 ∘ j) := (LeftInverse.injective (ψ.right_inv 1)).comp hj
  by_cases h : ∃ q, (ψ.invFun 1 ∘ j) q = p
  · obtain ⟨q, rfl⟩ := h
    rw [hi.extend_apply]
    simp only [comp_apply, ψ.right_inv, hj.extend_apply]
  · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨q, by
      rw [comp_apply, hq, ψ.left_inv]⟩]
    rfl

/-- The index of the tubes at a node, by the edge and the two branches. -/
def nodeIndexEquiv (A B : Type*) : Option (Option (A ⊕ B)) ≃ ((Fin 1 × Bool) ⊕ B) ⊕ A where
  toFun
    | none => .inl (.inl (0, true))
    | some none => .inl (.inl (0, false))
    | some (some (.inl x)) => .inr x
    | some (some (.inr x)) => .inl (.inr x)
  invFun
    | .inl (.inl (_, true)) => none
    | .inl (.inl (_, false)) => some none
    | .inl (.inr x) => some (some (.inr x))
    | .inr x => some (some (.inl x))
  left_inv := by rintro (_ | _ | x | x) <;> rfl
  right_inv := by
    rintro ((⟨i, e⟩ | x) | x)
    · obtain rfl := Subsingleton.elim i 0
      cases e <;> rfl
    · rfl
    · rfl

/-- **The exchange at a node.**  In the coordinates of the node, with `ψ` the motion into the
layers, the surgery along all tubes at the node is realised within a set over the contents of the
node and the disc at the far end by the surgery of the edge followed by the surgeries of the two
layers, conjugated by the motion. -/
theorem exists_nodeExchange (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB)
    (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (hψ : ∀ t p, (ψ.toFun t p).2 = p.2)
    (hψd : ∀ t p, |(ψ.toFun t p).1 - p.1| ≤ 4)
    (hψA : ∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
      ψ.toFun 1 (slotRot 1 q) = ((slotRot 1 q).1 + 2, (slotRot 1 q).2))
    (hψB : ∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
      ψ.toFun 1 (slotRot 2 q) = ((slotRot 2 q).1 - 2, (slotRot 2 q).2)) :
    ∃ ν f₀ S₀, IsSupportedExchange stdOr
        (fun x => stdFlip false ∘ nodeTubes id false τA τB x) ν f₀ S₀ ∧
      (∀ p ∈ S₀, |p.1| ≤ 8 ∧ (p.2 ∈ slotContent ∨ ‖(stdFlip false p).2 - 1‖ ≤ 206 / 100)) ∧
      ∀ p, ψ.toFun 1 (f₀ p) = extend (slotLayer 1 2)
          (slotLayer 1 2 ∘ fA) id
        (extend (slotLayer 2 (-2))
            (slotLayer 2 (-2) ∘ fB) id
          (ψ.toFun 1 (claspSurgery p))) := by
  obtain ⟨νA, SA, hSA, hcA⟩ := hA.exchange
  obtain ⟨νB, SB, hSB, hcB⟩ := hB.exchange
  set jA : ℝ × ℂ → ℝ × ℂ := slotLayer 1 2 with hjA
  set jB : ℝ × ℂ → ℝ × ℂ := slotLayer 2 (-2) with hjB
  have hsm : ∀ (k : Fin 3) (c : ℝ), ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (ψ.invFun 1 ∘ slotLayer k c) := fun k c =>
    (ψ.contMDiff_inv 1).comp
      (contDiff_iff_contDiffAt.2 fun z => (smoothPosAt_slotShift k c z).1).contMDiff
  have hiA : Injective (ψ.invFun 1 ∘ jA) :=
    (LeftInverse.injective (ψ.right_inv 1)).comp (slotLayer_injective 1 2)
  have hiB : Injective (ψ.invFun 1 ∘ jB) :=
    (LeftInverse.injective (ψ.right_inv 1)).comp (slotLayer_injective 2 (-2))
  have hA' := hSA.map (hsm 1 2) hiA (preserves_symm_slotShift ψ 1 2)
  have hB' := hSB.map (hsm 2 (-2)) hiB (preserves_symm_slotShift ψ 2 (-2))
  have htA : ∀ x t w, ‖w‖ < 1 → ψ.invFun 1 (jA (τA x (t, w))) = slotRot 1 (τA x (t, w)) :=
    fun x t w hw => by
      rw [show jA (τA x (t, w)) = ψ.toFun 1 (slotRot 1 (τA x (t, w))) from
        (hψA _ (hA.tube_cases x t hw)).symm, ψ.left_inv]
  have htB : ∀ x t w, ‖w‖ < 1 → ψ.invFun 1 (jB (τB x (t, w))) = slotRot 2 (τB x (t, w)) :=
    fun x t w hw => by
      rw [show jB (τB x (t, w)) = ψ.toFun 1 (slotRot 2 (τB x (t, w))) from by
        rw [hψB _ (hB.tube_cases x t hw), hjB, sub_eq_add_neg]; rfl, ψ.left_inv]
  have h1 := isSupportedExchange_edge.comp hB' fun x t w hw => by
    show ψ.invFun 1 (jB (τB x (t, w))) ∉ _
    rw [htB x t w hw]
    exact slotRot_notMem_edgeSupport (by decide) (hB.tube_cases x t hw)
  have h2 := h1.comp hA' fun x t w hw => by
    rintro (hm | ⟨q, hq, e⟩)
    · change ψ.invFun 1 (jA (τA x (t, w))) ∈ _ at hm
      rw [htA x t w hw] at hm
      exact slotRot_notMem_edgeSupport (by decide) (hA.tube_cases x t hw) hm
    · have e' : q.1 + -2 = (τA x (t, w)).1 + 2 :=
        congrArg Prod.fst ((LeftInverse.injective (ψ.right_inv 1)) e)
      linarith [(abs_lt.1 (hcB hq).1).2, (abs_lt.1 (hcA (hSA.tube_mem x t w hw)).1).1]
  refine ⟨_, _, _, (h2.reindex (nodeIndexEquiv A B)).congr_tubes ?_, ?_, fun p => ?_⟩
  · rintro (_ | _ | x | x) t w hw
    · rfl
    · show stdFlip false (nodeMap id false 0 (stdTube (t, w))) = stdTube (t, w)
      simp [nodeMap, stdFlip_false_involutive, slotRot_zero]
    · show stdFlip false (nodeMap id false 1 (τA x (t, w))) = _
      simp only [nodeMap, id, Prod.mk.eta, stdFlip_false_involutive]
      exact (htA x t w hw).symm
    · show stdFlip false (nodeMap id false 2 (τB x (t, w))) = _
      simp only [nodeMap, id, Prod.mk.eta, stdFlip_false_involutive]
      exact (htB x t w hw).symm
  · have hback : ∀ q, (ψ.invFun 1 q).2 = q.2 ∧ |(ψ.invFun 1 q).1 - q.1| ≤ 4 := fun q => by
      have h1 := hψ 1 (ψ.invFun 1 q)
      have h2 := hψd 1 (ψ.invFun 1 q)
      rw [ψ.right_inv] at h1 h2
      exact ⟨h1.symm, by rwa [abs_sub_comm]⟩
    rintro p (((hp | hp) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · obtain ⟨b1, -, b3⟩ := tubeRegion_bounds hp
      exact ⟨b1.trans (by norm_num), Or.inl (Or.inl (mem_closedBall_iff_norm.2
        (b3.trans (by norm_num))))⟩
    · rw [mem_flip_image] at hp
      refine ⟨?_, Or.inr hp.2⟩
      have := hp.1
      rw [stdFlip_false_apply] at this
      exact this.trans (by norm_num)
    · obtain ⟨e2, e1⟩ := hback (jB q)
      obtain ⟨c1, c2⟩ := hcB hq
      refine ⟨?_, Or.inl ?_⟩
      · rw [abs_le] at e1 ⊢
        obtain ⟨d1, d2⟩ := abs_lt.1 c1
        simp only [comp_apply, hjB, slotLayer] at e1 ⊢
        constructor <;> linarith [e1.1, e1.2]
      · rw [comp_apply, e2]
        exact slotDir_mul_mem_slotContent (by decide) c2
    · obtain ⟨e2, e1⟩ := hback (jA q)
      obtain ⟨c1, c2⟩ := hcA hq
      refine ⟨?_, Or.inl ?_⟩
      · rw [abs_le] at e1 ⊢
        obtain ⟨d1, d2⟩ := abs_lt.1 c1
        simp only [comp_apply, hjA, slotLayer] at e1 ⊢
        constructor <;> linarith [e1.1, e1.2]
      · rw [comp_apply, e2]
        exact slotDir_mul_mem_slotContent (by decide) c2
  · simp only [comp_apply]
    rw [extend_symm_apply ψ (slotLayer_injective 1 2),
      extend_symm_apply ψ (slotLayer_injective 2 (-2))]

end RootedSlab

end Clasper

end
