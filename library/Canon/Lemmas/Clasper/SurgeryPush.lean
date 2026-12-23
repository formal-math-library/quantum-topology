/-
Surgery through two systems of solid tori which differ by a diffeomorphism fixing the link gives
equivalent links.
-/
import Canon.Lemmas.Clasper.SurgeryEquivalent
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Manifold.OpensExtend

/-!
# Surgery and diffeomorphisms fixing the link

A diffeomorphism of the manifold which preserves the orientation carries a regluing along solid
tori to a regluing along their images.  So, if the solid tori of a second surgery are the images
of those of a graph clasper under such a diffeomorphism, supported in the neighbourhood of the
clasper and fixing the link, then both surgeries give equivalent links: the conjugate of the
second map realises the surgery along the solid tori of the first.

## Main results

* `Clasper.IsTubeRegluing.conj`: the conjugate of a regluing by a diffeomorphism.
* `Clasper.Link.equivalent_of_isTubeRegluing_of_diffeomorph`: invariance of the result of surgery
  under diffeomorphisms of the framed link in the complement of the link.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The inverse of a diffeomorphism which preserves the orientation preserves it. -/
theorem preserves_diffeomorph_symm (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) :
    o.Preserves o Φ.symm := by
  intro x
  have h1 : o.PreservesAt o (Φ.symm ∘ Φ) (Φ.symm x) :=
    (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Φ.symm_apply_apply z).symm)
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (hor (Φ.symm x)) h1
    (Φ.symm.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
  rwa [Φ.apply_symm_apply] at h2

/-- **The conjugate of a regluing.**  A diffeomorphism which preserves the orientation carries a
regluing inside the manifold to a regluing along the images of the solid tori. -/
theorem IsTubeRegluing.conj {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeRegluing o κ o f ν) (hC : IsClosed (GraphClasper.tubeCores κ))
    (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) :
    IsTubeRegluing o (fun x => Φ ∘ κ x) o (Φ ∘ f ∘ Φ.symm) (fun x => Φ ∘ ν x) := by
  obtain ⟨hsm, hinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hcores : GraphClasper.tubeCores (fun x => Φ ∘ κ x) = Φ '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ Φ
  have hmem : ∀ y, y ∈ (Φ '' GraphClasper.tubeCores κ)ᶜ →
      Φ.symm y ∈ (GraphClasper.tubeCores κ)ᶜ := fun y hy hm => hy ⟨_, hm, Φ.apply_symm_apply y⟩
  have hsymm := preserves_diffeomorph_symm Φ hor
  have hfAt : ∀ q ∈ (GraphClasper.tubeCores κ)ᶜ, ContMDiffAt I I ∞ f q :=
    fun q hq => hsm.contMDiffAt (hC.isOpen_compl.mem_nhds hq)
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨?_, ?_, ?_, fun x => Φ.contMDiff.comp_contMDiffOn (hνs x), fun x q hq => ?_,
    fun x x' q hq q' hq' => ?_, ?_, ?_, fun x t φ r hr => ?_⟩
  · rw [hcores]
    exact Φ.contMDiff.comp_contMDiffOn (hsm.comp Φ.symm.contMDiff.contMDiffOn hmem)
  · rw [hcores]
    exact fun y hy z hz e => Φ.symm.injective (hinj (hmem y hy) (hmem z hz) (Φ.injective e))
  · rw [hcores]
    intro y hy
    have d1 : MDifferentiableAt I I Φ.symm y := Φ.symm.contMDiff.mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt I I f (Φ.symm y) :=
      (hfAt _ (hmem y hy)).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (hor _)
      (Manifold.Orientation.PreservesAt.comp (hfor _ (hmem y hy)) (hsymm y) d2 d1)
      (Φ.contMDiff.mdifferentiableAt (by simp)) (d2.comp y d1)
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (hνo x q hq)
      (Φ.contMDiff.mdifferentiableAt (by simp))
      (((hνs x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · exact ⟨fun e => (hνinj x x' q hq q' hq').1 (Φ.injective e),
      fun e => congrArg Φ ((hνinj x x' q hq q' hq').2 e)⟩
  · rw [hcores]
    rintro x s ⟨y, hy, e⟩
    exact hcore x s ⟨Φ.symm y, hmem y hy, Φ.injective e⟩
  · rw [hcores]
    refine eq_univ_of_forall fun y => ?_
    have h1 : Φ.symm y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
        ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [hcov]
      exact mem_univ _
    rcases h1 with ⟨p, hp, e⟩ | h1
    · refine Or.inl ⟨Φ p, fun ⟨q, hq, eq⟩ => hp (Φ.injective eq ▸ hq), ?_⟩
      show Φ (f (Φ.symm (Φ p))) = y
      rw [Φ.symm_apply_apply, e, Φ.apply_symm_apply]
    · obtain ⟨x, p, hp, e⟩ := mem_iUnion.1 h1
      exact Or.inr (mem_iUnion.2 ⟨x, p, hp, (congrArg Φ e).trans (Φ.apply_symm_apply y)⟩)
  · show Φ (f (Φ.symm (Φ (κ x _)))) = Φ (ν x _)
    rw [Φ.symm_apply_apply, hglue x t φ r hr]

namespace Link

variable [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}

/-- **Surgery does not see a diffeomorphism of the framed link which fixes the link.**  Let `f`
realise surgery along the solid tori `κ` of a graph clasper and `f'` along solid tori `κ'`, both
supported in the neighbourhood `N` of the clasper, and let `Φ` be an orientation-preserving
diffeomorphism supported in `N` which fixes the link and carries `κ` to `κ'`, up to numbering and
direction.  Then the two results are equivalent links. -/
theorem equivalent_of_isTubeRegluing_of_diffeomorph {γ γ₁ γ₂ : Link I M P c}
    {G : GraphClasper o γ.carrier} {N : Set M}
    {κ ν κ' ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : IsTubeRegluing o κ o f ν) (h' : IsTubeRegluing o κ' o f' ν')
    (hC' : IsClosed (GraphClasper.tubeCores κ')) {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p)
    (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) {C : Set M} (hC : IsCompact C) (hCN : C ⊆ N)
    (hΦC : ∀ p, p ∉ C → Φ p = p) (hΦγ : ∀ p ∈ γ.carrier, Φ p = p)
    (e : Fin G.numEdges × Bool ≃ Fin G.numEdges × Bool) (S : Fin G.numEdges × Bool → Bool)
    (hΦκ : ∀ z t (w : ℂ), ‖w‖ < 1 → Φ (κ z (t, w)) = κ' (e z) (turn (S z) (t, w)))
    (h₁a : ∀ i t, γ₁.arc i t = f (γ.arc i t)) (h₁ : ∀ j s, γ₁.toFun j s = f (γ.toFun j s))
    (h₂a : ∀ i t, γ₂.arc i t = f' (γ.arc i t)) (h₂ : ∀ j s, γ₂.toFun j s = f' (γ.toFun j s)) :
    γ₁.Equivalent γ₂ := by
  have := γ.isManifold
  obtain ⟨ends, twist, χ, hA, hN, hκ'⟩ := id hκ
  rcases isEmpty_or_nonempty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) with hc | hc
  · rw [iUnion_of_empty] at hN
    have hid : ∀ {u : M → M} {L : Set M}, L ⊆ N → (∀ p, p ∉ L → u p = p) → ∀ p, u p = p :=
      fun hLN hu p => hu p fun hp => by simpa [hN] using hLN hp
    have e' : γ₁ = γ₂ := Link.ext (fun i t => by rw [h₁a, h₂a, hid hKN hfK, hid hKN' hfK'])
      fun j s => by rw [h₁, h₂, hid hKN hfK, hid hKN' hfK']
    exact e' ▸ Equivalent.refl γ₁
  obtain ⟨c₀⟩ := hc
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [hA.finrank_eq c₀]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hΦC' : ∀ p, p ∉ C → Φ.symm p = p := fun p hp => by
    conv_lhs => rw [← hΦC p hp]
    exact Φ.symm_apply_apply p
  -- the conjugate of the second map realises the surgery along the first solid tori
  have h1 := IsTubeExchange.reindex e (h'.conj hC' Φ.symm (preserves_diffeomorph_symm Φ hor))
  have h2 : IsTubeExchange o κ (fun z p => Φ.symm (ν' (e z) (turn (S z) p)))
      (Φ.symm ∘ f' ∘ Φ.symm.symm) :=
    (h1.turn S).congr_tube fun z t w hw => by
      show κ z (t, w) = Φ.symm (κ' (e z) (turn (S z) (t, w)))
      rw [← hΦκ z t w hw, Φ.symm_apply_apply]
  have hid2 : ∀ p, p ∉ K' ∪ C → (Φ.symm ∘ f' ∘ Φ.symm.symm) p = p := fun p hp => by
    show Φ.symm (f' (Φ p)) = p
    rw [hΦC p fun hm => hp (Or.inr hm), hfK' p fun hm => hp (Or.inl hm),
      hΦC' p fun hm => hp (Or.inr hm)]
  obtain ⟨g, L, hL, hLN, hgL, hg⟩ := hκ.exists_diffeomorph_of_isTubeRegluing h h2 hK hKN hfK
    (hK'.union hC) (union_subset hKN' hCN) hid2
  have hg' : ∀ p ∈ γ.carrier, (g.trans Φ) (f p) = f' p := fun p hp => by
    show Φ (g (f p)) = f' p
    rw [hg p hp]
    show Φ (Φ.symm (f' (Φ p))) = f' p
    rw [Φ.apply_symm_apply, hΦγ p hp]
  refine hA.equivalent_of_diffeomorph (g.trans Φ) (hL.union hC) (hN ▸ union_subset hLN hCN)
    (fun p hp => ?_) (fun i t => ?_) fun j s => ?_
  · show Φ (g p) = p
    rw [hgL p fun hm => hp (Or.inl hm), hΦC p fun hm => hp (Or.inr hm)]
  · rw [h₂a, h₁a, hg' _ (γ.arc_mem_carrier i t)]
  · rw [h₂, h₁, hg' _ (γ.circle_mem_carrier j s)]

end Link

end Clasper
