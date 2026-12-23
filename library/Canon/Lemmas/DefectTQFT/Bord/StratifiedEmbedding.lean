/-
Embeddings of spaces with labelled, oriented pieces.
-/
import Canon.Lemmas.DefectTQFT.Bord.Coordinates

/-!
# Embeddings that keep oriented strata

An embedding of spaces with labelled, oriented pieces is an isomorphism onto its image when it keeps
the strata and is piecewise linear in both directions.

## Main definition

* `DefectTQFT.Coordinates.IsStratifiedEmbedding`

## Main results

* `Coordinates.keepsAt_of_linear`: maps that are linear in the coordinates.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.Coordinates

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {X Y Z : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {D : Coordinates L c X} {E : Coordinates L c Y}
  {F : Coordinates L c Z}

variable (D E) in
/-- The map `f` is an isomorphism onto its image: it is an embedding, keeps the strata and is
piecewise linear in both directions. -/
structure IsStratifiedEmbedding (f : X → Y) : Prop where
  isEmbedding : IsEmbedding f
  keepsAt : ∀ x, D.KeepsAt E f x
  isPL_symm : ∀ x, PL.IsAffineSelectionAt (E.val ∘ f) D.val x

theorem IsStratifiedEmbedding.comp {f : X → Y} {g : Y → Z} (hg : E.IsStratifiedEmbedding F g)
    (hf : D.IsStratifiedEmbedding E f) : D.IsStratifiedEmbedding F (g ∘ f) where
  isEmbedding := hg.isEmbedding.comp hf.isEmbedding
  keepsAt x := (hg.keepsAt _).comp (hf.keepsAt x)
  isPL_symm x := by
    classical
    obtain ⟨u, hu, A, hA⟩ := hf.isPL_symm x
    obtain ⟨v, hv, B, hB⟩ := hg.isPL_symm (f x)
    refine ⟨u ∩ f ⁻¹' v, inter_mem hu (hf.isEmbedding.continuous.continuousAt hv),
      Finset.image₂ (fun a b => a.comp b) A B, fun y hy => ?_⟩
    obtain ⟨a, ha, hay⟩ := hA y hy.1
    obtain ⟨b, hb, hby⟩ := hB (f y) hy.2
    exact ⟨a.comp b, Finset.mem_image₂_of_mem ha hb, by
      rw [hay, Function.comp_apply, hby]
      rfl⟩

/-- A map that is linear in the coordinates keeps the strata if it keeps labels and the orientation
of the simplices of full dimension. -/
theorem keepsAt_of_linear {f : X → Y} {g : ℕ → ℕ → ℝ}
    (hf : ∀ x, E.val (f x) = ∑ v ∈ D.vertices, D.val x v • g v)
    (hl : ∀ x, E.label (f x) = D.label x)
    (ho : ∀ ⦃k : ℕ⦄ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k) (x : X) (σ : Σ i, L i),
      (∀ v, D.val x v ≠ 0 ↔ v ∈ s) → (∀ v, E.val (f x) v ≠ 0 ↔ v ∈ t) → D.label x = some σ →
        k + c = σ.1 + 1 → frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) ≠ 0 →
          0 < ((D.orient s : ℤ) : ℝ) * ((E.orient t : ℤ) : ℝ) *
            frameDet t ht fun j => g (s.orderEmbOfFin hs j)) (x : X) : D.KeepsAt E f x := by
  let a : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    ∑ v ∈ D.vertices, (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (g v)
  have ha (x : X) : E.val (f x) = a (D.val x) := by simp [a, hf, LinearMap.sum_apply]
  have hc : Continuous f := E.isEmbedding.isInducing.continuous_iff.2 <| by
    rw [show E.val ∘ f = fun x => ∑ v ∈ D.vertices, D.val x v • g v from funext hf]
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp D.isEmbedding.continuous).smul continuous_const
  refine ⟨.of_forall fun y => hc.continuousAt, PL.isAffineSelectionAt_of_eventually_eq_affine
    a.toAffineMap (.of_forall ha), .of_forall hl, univ, univ_mem,
    fun k s t hs ht p hk hp h0 h0' => ?_⟩
  have hsD : s ⊆ D.vertices := fun v hv => by
    by_contra h
    exact ((hp.vertex ⟨0, hk⟩).2.1 v).2 hv (D.val_eq_zero _ v h)
  have hpv (i : Fin k) : E.val (f (p i)) =
      ∑ j, D.val (p i) (s.orderEmbOfFin hs j) • g (s.orderEmbOfFin hs j) := by
    rw [hf, ← Finset.sum_subset hsD fun v _ hv => by
      rw [not_not.1 fun h => hv (((hp.vertex i).2.1 v).1 h), zero_smul]]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  have hdet : frameDet t ht (fun i => E.val (f (p i))) =
      frameDet s hs (fun i => D.val (p i)) * frameDet t ht fun j => g (s.orderEmbOfFin hs j) := by
    rw [frameDet, frameDet, frameDet, ← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, hpv]
  obtain ⟨-, h1, h2, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  have hs0 := vol_ne_zero_iff.1 h0
  have ht0 := vol_ne_zero_iff.1 h0'
  have h3 := ho s t hs ht _ σ h1 h2 hσ hσc (right_ne_zero_of_mul (hdet ▸ ht0))
  have h4 := mul_pos h3 (mul_self_pos.2 hs0)
  rw [vol, vol, show frameDet t ht (fun a => E.val ((f ∘ p) a)) = _ from hdet]
  refine lt_of_lt_of_eq h4 ?_
  ring

end DefectTQFT.Coordinates
