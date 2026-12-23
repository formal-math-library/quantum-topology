/-
Motions inside one slab of a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Corner
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Lemmas.Port.Topology.Shrinking

/-!
# Motions inside one slab

An isotopy keeps `P` as soon as it moves the curves that bound `P` in the boundary along
themselves, since a point of the boundary off these curves cannot pass from one side of them to
the other. So an isotopy of one slab with compact support which moves the ends of the edges only
in their height extends to an isotopy that keeps `P`. Such is the slide of the heights that makes
a level near the middle disc the middle one.

## Main results

* `SkeinStructure.Guts.keepsSet_of_frontier`: isotopies keeping the curves keep `P`.
* `SkeinStructure.Guts.DiscSystem.exists_keepsSet_slab`: motions of a slab extend.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- An isotopy of `X` each stage of which keeps the curves bounding `P` keeps `P`. -/
theorem keepsSet_of_frontier (hPc : IsClosed P) (hsub : P ⊆ TopManifold.boundary 3 X)
    {h : I → X ≃ₜ X} (hc : Continuous fun p : I × X => h p.1 p.2) (h0 : h 0 = Homeomorph.refl X)
    (hfix : ∀ t x, h t x ∈ P ∩ parabolic P ↔ x ∈ P ∩ parabolic P) : KeepsSet P h := by
  have hmove : ∀ t x, x ∈ TopManifold.boundary 3 X → (h t x ∈ P ↔ x ∈ P) := by
    intro t x hx
    by_cases hxQ : x ∈ P ∩ parabolic P
    · exact iff_of_true ((hfix t x).2 hxQ).1 hxQ.1
    let γ : I → X := fun s => h s x
    have hγc : Continuous γ := hc.comp (continuous_id.prodMk continuous_const)
    have hγ : ∀ s, γ s ∈ TopManifold.boundary 3 X ∧ ¬ (γ s ∈ P ∧ γ s ∈ parabolic P) := fun s =>
      ⟨TopManifold.image_boundary (n := 3) (h s) ▸ mem_image_of_mem _ hx,
        fun hm => hxQ ((hfix s x).1 hm)⟩
    have hA : γ ⁻¹' P = (γ ⁻¹' parabolic P)ᶜ := by
      ext s
      refine ⟨fun hs hp => (hγ s).2 ⟨hs, hp⟩, fun hs => ?_⟩
      by_contra hP
      exact hs (subset_closure ⟨(hγ s).1, hP⟩)
    have hclopen : IsClopen (γ ⁻¹' P) :=
      ⟨hPc.preimage hγc, hA ▸ (isClosed_closure.preimage hγc).isOpen_compl⟩
    have hγ0 : γ 0 = x := by simp [γ, h0]
    rcases isClopen_iff.1 hclopen with he | hu
    · exact iff_of_false (eq_empty_iff_forall_notMem.1 he t)
        (hγ0 ▸ eq_empty_iff_forall_notMem.1 he 0)
    · exact iff_of_true (eq_univ_iff_forall.1 hu t) (hγ0 ▸ eq_univ_iff_forall.1 hu 0)
  refine ⟨hc, h0, fun t => subset_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmove t x (hsub hx)).2 hx
  · have hyb : (h t).symm y ∈ TopManifold.boundary 3 X :=
      TopManifold.image_boundary (n := 3) (h t).symm ▸ mem_image_of_mem _ (hsub hy)
    exact ⟨(h t).symm y, (hmove t _ hyb).1 (by rwa [(h t).apply_symm_apply]),
      (h t).apply_symm_apply y⟩

/-- The product of a closed disc with the line, the model of a slab. -/
abbrev SlabModel : Type :=
  closedBall (0 : ℂ) 1 × ℝ

namespace DiscSystem

variable {m : ℕ} (D : DiscSystem P m)

/-- The ends of the edges of the disc `i`. -/
def edgeEnds (i : Fin m) : Set (closedBall (0 : ℂ) 1) :=
  {z | ‖(z : ℂ)‖ = 1 ∧ ((z : ℂ) ^ D.sides i).im = 0}

variable {D}

/-- The gaps of a disc are where the edge coordinate has negative imaginary part. -/
theorem rimGaps_eq (i : Fin m) :
    D.rimGaps i = {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ ((w : ℂ) ^ D.sides i).im < 0} := by
  ext w
  simp only [rimGaps, edges, mem_ofPred_eq, not_and, not_le]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The curves bounding `P` cross a slab at the ends of the edges only. -/
theorem mem_edgeEnds_of_slab_mem {i : Fin m} {p : SlabModel}
    (hP : D.slab i p ∈ P) (hp : D.slab i p ∈ parabolic P) : p.1 ∈ D.edgeEnds i := by
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, him⟩ := (D.slab_mem_iff i _).1 hP
  refine ⟨hz, le_antisymm ?_ him⟩
  have hc : IsClosed {w : closedBall (0 : ℂ) 1 | ((w : ℂ) ^ D.sides i).im ≤ 0} :=
    isClosed_le (Complex.continuous_im.comp ((continuous_subtype_val).pow _)) continuous_const
  exact closure_minimal (fun w hw => hw.2.le) hc
    (rimGaps_eq (D := D) i ▸ (slab_mem_parabolic_iff i (z, t)).1 hp)

/-- The slab of a disc has only its own points. -/
theorem slab_notMem_range {i j : Fin m} (hij : j ≠ i) (p : SlabModel) :
    D.slab j p ∉ range (D.slab i) := fun h =>
  disjoint_left.1 (D.disjoint_range hij) (mem_range_self p) h

/-- **Motions of a slab extend.** An isotopy of a slab with compact support which moves the ends of
the edges only in their height gives an isotopy of `X` which keeps `P`. -/
theorem exists_keepsSet_slab [T2Space X] (hPc : IsClosed P) (hsub : P ⊆ TopManifold.boundary 3 X)
    (i : Fin m) {h : I → SlabModel ≃ₜ SlabModel}
    (hc : Continuous fun p : I × SlabModel => h p.1 p.2) (h0 : h 0 = Homeomorph.refl SlabModel)
    {K : Set SlabModel} (hK : IsCompact K) (hout : ∀ t, ∀ p ∉ K, h t p = p)
    (hend : ∀ t p, p.1 ∈ D.edgeEnds i → (h t p).1 = p.1) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧ (∀ t p, H t (D.slab i p) = D.slab i (h t p)) ∧
      ∀ t, ∀ x ∉ D.slab i '' K, H t x = x := by
  have hj := D.isOpenEmbedding_slab i
  choose H hH hHout using fun t => Port.exists_homeomorph_extend hj (h t) hK (hout t)
  have hH0 : H 0 = Homeomorph.refl X := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range (D.slab i)
    · obtain ⟨p, rfl⟩ := hx
      rw [hH, h0]
      rfl
    · exact hHout 0 x fun hx' => hx (image_subset_range _ _ hx')
  have hHc : Continuous fun p : I × X => H p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ range (D.slab i)
    · obtain ⟨p, rfl⟩ := hx
      have he : IsOpenEmbedding (Prod.map id (D.slab i) : I × SlabModel → I × X) :=
        IsOpenEmbedding.id.prodMap hj
      rw [show (t, D.slab i p) = Prod.map id (D.slab i) (t, p) from rfl, ← he.continuousAt_iff,
        show ((fun q : I × X => H q.1 q.2) ∘ Prod.map id (D.slab i)) =
          D.slab i ∘ fun q : I × SlabModel => h q.1 q.2 from funext fun q => hH q.1 q.2]
      exact (hj.continuous.comp hc).continuousAt
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        ((hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds
          fun hx' => hx (image_subset_range _ _ hx'))] with q hq
      exact (hHout q.1 q.2 hq).symm
  refine ⟨H, keepsSet_of_frontier hPc hsub hHc hH0 fun t x => ?_, hH, hHout⟩
  by_cases hx : x ∈ range (D.slab i)
  swap
  · rw [hHout t x fun hx' => hx (image_subset_range _ _ hx')]
  obtain ⟨p, rfl⟩ := hx
  have key : (h t p).1 = p.1 → (D.slab i (h t p) ∈ P ∩ parabolic P ↔
      D.slab i p ∈ P ∩ parabolic P) := fun he => by
    rcases hq : h t p with ⟨w, u⟩
    obtain ⟨z, s⟩ := p
    rw [hq] at he
    dsimp only at he
    subst he
    simp [slab_mem_parabolic_iff, D.slab_mem_iff]
  rw [hH]
  refine ⟨fun hm => ?_, fun hm => (key (hend t p (mem_edgeEnds_of_slab_mem hm.1 hm.2))).2 hm⟩
  -- the end reached is the image of the end of the same height
  have hqe := mem_edgeEnds_of_slab_mem hm.1 hm.2
  set q := h t p
  suffices hp : p.1 ∈ D.edgeEnds i from (key (hend t p hp)).1 hm
  obtain ⟨r, hr⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  have hφ : Function.Surjective fun s : ℝ => (h t (q.1, s)).2 := by
    have hφc : Continuous fun s : ℝ => (h t (q.1, s)).2 :=
      continuous_snd.comp ((h t).continuous.comp (continuous_const.prodMk continuous_id))
    have heq : ∀ s : ℝ, r < |s| → (h t (q.1, s)).2 = s := fun s hs => by
      rw [hout t _ fun hm => (hr s ⟨_, hm, rfl⟩).not_gt hs]
    refine hφc.surjective (Filter.tendsto_id.congr' ?_) (Filter.tendsto_id.congr' ?_)
    · filter_upwards [Filter.eventually_gt_atTop r] with s hs
      exact (heq s (hs.trans_le (le_abs_self s))).symm
    · filter_upwards [Filter.eventually_lt_atBot (-r)] with s hs
      exact (heq s ((lt_neg.1 hs).trans_le (neg_le_abs s))).symm
  obtain ⟨s, hs⟩ := hφ q.2
  have hqs : h t (q.1, s) = h t p := Prod.ext (hend t (q.1, s) hqe) hs
  rw [← (h t).injective hqs]
  exact hqe

end DiscSystem

end SkeinStructure.Guts

end
