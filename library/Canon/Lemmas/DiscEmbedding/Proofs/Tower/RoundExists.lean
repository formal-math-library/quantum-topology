/-
The round of the node step.
-/
import Canon.Lemmas.DiscEmbedding.Good.RoomCaps
import Canon.Lemmas.DiscEmbedding.Proofs.Good.SeparatedCircles
import Canon.Lemmas.DiscEmbedding.Proofs.Good.StoreyOrientation
import Canon.Lemmas.DiscEmbedding.Proofs.Good.ThinRoom
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RoomRound

/-!
# Rounds exist

A storey of height at least six on circles positive for one orientation, whose caps have null
double point loops off the body, has a round with the same body, negligible off it, whose circles
are positive again: the caps are made negligible in a thin room, the circles of their corners
bound discs which are separated, and fingers in the room so found give caps in a room with null
loops, on which the round stands.

## Main results

* `DiscEmbedding.exists_round`: the round.
-/

open Set Metric Function Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation (𝓡∂ 4) M} {X S : Set M}
  {P : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}

/-- **Rounds exist.**  On caps with null double point loops off the body stands a round with that
body, negligible off it, with positive circles again. -/
theorem exists_round [Finite κ] (hX : IsClosed X)
    (hc : IsPathConnected ((𝓡∂ 4).interior M \ X))
    (hC : ∀ k, IsTube (𝓡∂ 4) circlePeriods (C k))
    (hpos : ∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (C k ∘ collarSwap) 0) (hn : 6 ≤ n) (h : IsStorey (𝓡∂ 4) X C n P S)
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops (((𝓡∂ 4).interior M \ X) \ storeyBody P S))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ R : Round (𝓡∂ 4) X C n m, storeyBody R.caps R.body = storeyBody P S ∧
      (∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (if Even n then ν else -ν)).PreservesAt o
        (R.circle k ∘ collarSwap) 0) ∧
      IsNegligible (((𝓡∂ 4).interior M \ X) \ storeyBody P S)
        (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨hGc, -, -, -⟩ := h.storeyBody_spec hC
  have hJX : IsOpen ((𝓡∂ 4).interior M \ X) := ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hWc : IsPathConnected (((𝓡∂ 4).interior M \ X) \ storeyBody P S) := by
    obtain ⟨F, _, hFo, hFm, hF⟩ := (h.isSurfaceCovered.mono sdiff_subset).exists_family
    exact isPathConnected_diff_surfaces (by omega) hFo hFm hGc hF hJX (fun x hx => hx.1) hc
  obtain ⟨T, hT, -, hrepl⟩ := h.exists_isUpperCut
  -- negligible caps off the body
  obtain ⟨D₁, U₀, K₀, -, -, hU₀W, hU₀null, -, -, hD₁, -, -, hneg₁, r₁, h₁, hb₁⟩ :=
    h.exists_upperCaps (by omega) hC hX hdim o hWc hnull
  set P₁ := (fun d => (⟨d.1, D₁ d⟩ : Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)) '' P
  set S₁ := storeyBody P S ∪ ⋃ d ∈ P, (D₁ d).support
  have hsup₁ : ⋃ d ∈ P₁, d.2.support = ⋃ d ∈ P, (D₁ d).support := by
    simp only [P₁, biUnion_image]
  have hor₁ := h₁.exists_preservesOrientation (o := o) (ν := ν) hdim hC hpos
  have hnull₁ : ∀ d ∈ P₁, d.2.HasNullDoubleLoops
      (((𝓡∂ 4).interior M \ X) \ storeyBody P S) := by
    rintro _ ⟨d, hd, rfl⟩ pq hpq - x γ hγ
    refine hU₀null x γ fun t => ?_
    rw [hγ t]
    obtain ⟨-, -, hball⟩ := hD₁ d hd
    obtain ⟨h1, h2⟩ := (D₁ d).norm_pairs pq hpq
    have hr := (D₁ d).radius_pos
    exact hball _ _ (mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (by linarith))
      (mem_ball_zero_iff.2 (by linarith)) (by linarith [t.2.2]) t.2.1 (by ring)))
  rw [← hsup₁] at hneg₁
  -- caps in a thin component
  obtain ⟨D₂, U₁, U, ι₀, _, D₀, ε, η, ⟨_, r₂⟩, h₂, hb₂, hU₁, hU₁i, hU₁W, hKU₁, hloops₁, hU, hUc,
    hUU₁, hrest, hball₂, hneg₂, hneg₂W, hD₀, hor₀, hε0, hε, hη, hηr, hpairs, hcollar, htrace,
    hnull₂⟩ := h₁.exists_thinRoom (ν := if Even n then ν else -ν) (o := o) (T := T) hn hC hX hor₁
      (hb₁.symm ▸ hWc) (hb₁.symm ▸ hnull₁) (hb₁.symm ▸ hneg₁) (by rw [hsup₁]; exact hrepl D₁ r₁)
      (hb₁.symm ▸ hT _)
  rw [hb₁] at hb₂ hU₁W hloops₁ hUU₁ hrest hneg₂W hD₀ h₂
  set P₂ := (fun d => (⟨d.1, D₂ d⟩ : Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)) '' P₁
  set S₂ := storeyBody P S ∪ ⋃ d ∈ P₁, (D₂ d).support
  have r₁₂ := r₁.trans hb₁ r₂
  have hsup₂ : ⋃ d ∈ P₂, d.2.support = ⋃ d ∈ P₁, (D₂ d).support := by
    simp only [P₂, biUnion_image]
  have hcut₂ : IsUpperCut (𝓡∂ 4) X P₂ S₂ n fun j => T j ∪ ⋃ d ∈ P₂, d.2.support := by
    have h' := hrepl (fun d => D₂ ⟨d.1, D₁ d⟩) r₁₂
    simp only [P₂, S₂, P₁, image_image, biUnion_image]
    exact h'
  have hor₂ := h₂.exists_preservesOrientation (o := o) (ν := ν) hdim hC hpos
  -- separated discs
  obtain ⟨N, V, k₀, hN, hKN, hNi, hV, hk₀, hVW, hNV, hcomp, hVloops⟩ :=
    h₂.exists_separatedNbhd (ν := if Even n then ν else -ν) (o := o) (T := T) hn hC hX hor₂
      (by rw [hb₂]; exact hWc) (by rw [hb₂]; exact hT _) hcut₂ hU₁ hU₁i (by rw [hb₂]; exact hU₁W)
      (by rw [hsup₂]; exact hKU₁) (by rw [hb₂]; exact hloops₁) hU hUc (by rw [hb₂]; exact hUU₁)
      (by rw [hb₂]; exact hrest) (forall_mem_image.2 hball₂) (hsup₂ ▸ hneg₂)
      (by rw [hsup₂, hb₂]; exact hneg₂W) D₀ (by rw [hb₂]; exact hD₀) hor₀ hε0 hε hη hηr hpairs
      hcollar htrace (forall_mem_image.2 hnull₂)
  rw [hb₂] at hVW hNV hVloops
  -- fingers in the room
  set Ω := pathComponentIn V k₀
  have hΩ : IsOpen Ω := hV.pathComponentIn k₀
  have hΩV : Ω ⊆ V := pathComponentIn_subset
  have hrestΩ : IsOpen (V \ Ω) := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    refine Filter.mem_of_superset ((hV.pathComponentIn p).mem_nhds (mem_pathComponentIn_self hp.1))
      fun q hq => ⟨pathComponentIn_subset hq, fun hqΩ => hp.2 ?_⟩
    show p ∈ pathComponentIn V k₀
    rw [← pathComponentIn_congr hqΩ, pathComponentIn_congr hq]
    exact mem_pathComponentIn_self hp.1
  obtain ⟨D₃, ⟨_, r₃⟩, hD₃, hD₃N, hneg₃, hneg₃W, h₃, hb₃⟩ := h₂.exists_roomCaps (T := T)
    (U := Ω) (U' := Ω) (by omega) hC hdim o hX hcut₂ hN (hsup₂ ▸ hKN) hNi hV
    (by rw [hb₂]; exact hNV) hV subset_rfl (by rw [hb₂]; exact hVW) hΩ hΩV hrestΩ
    (fun A hA hAV hne => hA.subset_left_of_subset_union hΩ hrestΩ disjoint_sdiff_self_right
      (fun p hp => (em (p ∈ Ω)).imp id fun hp' => ⟨hAV hp, hp'⟩) hne)
    (fun d hd => (hcomp d hd).1) fun d hd pq hpq hs x γ hγ => by
      have hm : ∀ t, (γ t : M) ∈ Ω := fun t => by
        rw [hγ t]
        obtain ⟨h1, h2⟩ := d.2.norm_pairs pq hpq
        have hr := d.2.radius_pos
        exact (hcomp d hd).1 _ _ (mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1
          (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith))
          (by linarith [t.2.2]) t.2.1 (by ring)))
      have hx : (x : M) ∈ Ω := by simpa using hm 0
      let γ' : Path (⟨x, hx⟩ : ↥Ω) ⟨x, hx⟩ :=
        { toFun := fun t => ⟨γ t, hm t⟩
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      exact ((hcomp d hd).2 pq hpq hs _ γ' hγ).map
        ⟨inclusion hΩV, continuous_inclusion hΩV⟩
  rw [hb₂] at hneg₃W hb₃ h₃
  set P₃ := (fun d => (⟨d.1, D₃ d⟩ : Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)) '' P₂
  set S₃ := storeyBody P S ∪ ⋃ d ∈ P₂, (D₃ d).support
  have hsup₃ : ⋃ d ∈ P₃, d.2.support = ⋃ d ∈ P₂, (D₃ d).support := by
    simp only [P₃, biUnion_image]
  have r₁₂₃ := r₁₂.trans (D₂ := D₃) (by
      simp only [P₂, S₂, P₁, image_image, biUnion_image] at hb₂
      exact hb₂) (by
      simp only [P₂, S₂, P₁, image_image, biUnion_image] at r₃
      exact r₃)
  have hcut₃ : IsUpperCut (𝓡∂ 4) X P₃ S₃ n fun j => T j ∪ ⋃ d ∈ P₃, d.2.support := by
    have h' := hrepl _ r₁₂₃
    simp only [P₃, S₃, P₂, P₁, image_image, biUnion_image]
    exact h'
  have hball₃ : ∀ d ∈ P₃, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ Ω :=
    forall_mem_image.2 fun d hd => (hD₃ d hd).2
  have hVi : V ⊆ (𝓡∂ 4).interior M := fun p hp => (hVW hp).1.1
  have hDT := hcut₃.exists_dualTori_room h₃ hC (T := T) (by omega) k₀ hN
    (union_subset (fun p hp => hKN (Or.inl hp)) (hsup₃ ▸ hD₃N)) hNi hV hVi
    (by rw [hb₃]; exact disjoint_left.2 fun p hp => (hVW hp).2) (by rw [hb₃]; exact hNV) hball₃
  have hVloops₃ : ∀ (x : ↥(((𝓡∂ 4).interior M \ X) \ storeyBody P₃ S₃)) (c : Path x x),
      (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
    rw [hb₃]
    exact hVloops
  obtain ⟨R, hR, hRpos, hRneg⟩ := h₃.exists_round_of_room (U := Ω) hdim hC hX
    (h₃.exists_preservesOrientation (o := o) (ν := ν) hdim hC hpos)
    (by rw [hb₃]; exact hWc) hΩ (isPathConnected_pathComponentIn hk₀)
    (by rw [hb₃]; exact hΩV.trans hVW) hball₃ (hsup₃ ▸ hneg₃) (by rw [hsup₃, hb₃]; exact hneg₃W)
    (fun p c => hVloops₃ _ (c.map _) fun t => hΩV (c t).2)
    (forall_mem_image.2 fun d hd => (hD₃ d hd).1) hDT hm
  exact ⟨R, hR.trans hb₃, hRpos, by rw [← hb₃]; exact hRneg⟩

end DiscEmbedding

end
