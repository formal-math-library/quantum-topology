/-
Down a bend of the side of a node.
-/
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Clear
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Lowered
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Up
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideSystems
import Canon.Lemmas.Surface.TypeCompact

/-!
# Down a bend

Two crossing systems of the side of a node miss a small disc.  Flows carry the chart of a bend
into it, there steps clear the axes of a diagram placed at the bend, and the cleared diagram is a
stabilisation of one placed at the side.

## Main results

* `FloerAnalysis.Link.Reaches.of_isBend_symm`: a side whose bend is reached is reached.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {V : Set M.carrier} {A : SplittingNode M}

/-- A point of a surface off two curve families with a disc about it off both. -/
theorem exists_disc_off {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {n : ℕ} {G H : Fin n → Circle → S} (hG : IsSystem ∅ G) (hH : IsSystem ∅ H) :
    ∃ (δ : ℂ → S) (O : Set ℂ), BP.IsDisc δ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧
      Disjoint (δ '' closedBall (0 : ℂ) 2) ((⋃ i, range (G i)) ∪ ⋃ i, range (H i)) := by
  have hcl : ∀ {G : Fin n → Circle → S}, IsSystem ∅ G → IsClosed (⋃ i, range (G i)) :=
    fun hG => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hG.isSmoothEmbedding i).contMDiff.continuous).isClosed
  obtain ⟨x, hxG, hxH⟩ := ((dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding hG.isSmoothEmbedding hG.disjoint)).inter_of_isOpen_left
    (dense_compl_iUnion_range
      (Diag.isCurveFamily_of_isSmoothEmbedding hH.isSmoothEmbedding hH.disjoint))
    (hcl hG).isOpen_compl).nonempty
  obtain ⟨δ, O, hδ, hO, -, hsub⟩ := BP.exists_disc_within x
    (((hcl hG).union (hcl hH)).isOpen_compl.mem_nhds fun hx => hx.elim hxG hxH)
  exact ⟨δ, O, hδ, hO, disjoint_left.2 fun y hy hy' => hsub hy hy'⟩

/-- **Down a bend.**  When a bend of the side of a node is reached, so is the side. -/
theorem Reaches.of_isBend_symm [ConnectedSpace M.carrier] {st : OnComponents r}
    (h : Reaches st L V) (hcomp : Surjective st.2.2) (hb : IsBend A.middle.lowSide V) :
    Reaches st L A.middle.lowSide := by
  obtain ⟨k₀, P₀, comp₀, L₀, e₁, hk₀, hst₀, hL₀, hP₀⟩ := h
  refine Reaches.trans hst₀ hL₀ ?_
  obtain ⟨S₀, i₁, i₂, i₃, i₄, e₀, hS, hemb, hsm, himm, hr, hor⟩ :=
    exists_surface (N := A) (Relation.ReflTransGen.refl)
  have := hS.compactSpace
  have := hS.connectedSpace
  have h₀ : IsFrontierSurface A.middle.lowSide e₀ := ⟨hemb, hsm, himm, hr, hor⟩
  obtain ⟨G, H, hG, hH, hGH, hGnull, hHnull⟩ := exists_crossingSystems A hemb hsm himm hr
  obtain ⟨δ, O, hδ, hO, hδG⟩ := exists_disc_off hG hH
  -- the chart goes into a small part of the disc
  set T : Set M.carrier := e₀ '' (δ '' ball (0 : ℂ) (1 / 4))ᶜ
  have hbO : ball (0 : ℂ) (1 / 4) ⊆ O :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans hO)
  have hT : IsClosed T :=
    ((hδ.isOpen_image isOpen_ball hbO).isClosed_compl.isCompact.image hemb.continuous).isClosed
  have hx : e₀ (δ 0) ∉ T := fun ⟨y, hy, hye⟩ =>
    hy (hemb.injective hye ▸ mem_image_of_mem δ (mem_ball_self (by norm_num)))
  obtain ⟨C, hCc, hxC, hCT⟩ := exists_compact_subset hT.isOpen_compl hx
  obtain ⟨V', ψ, hψ, hψC, hflow⟩ := exists_isBendChart_moved (isFlatSide_lowSide A) hb
    (hr.le (mem_range_self (δ 0))) isOpen_interior hxC
  have hC : ψ.source ⊆ C := hψC.trans interior_subset
  obtain ⟨k, P, comp, L₁, e, hk, hst, hL, hP⟩ := Reaches.of_isFlowMovable (L := L₀)
    ⟨k₀, P₀, comp₀, L₀, e₁, hk₀, .refl, Knot.Link.IsotopicB.of_eq rfl, hP₀⟩ hflow.symm
  refine Reaches.trans hst hL ?_
  have hin : ∀ y, e₀ y ∈ C → y ∈ δ '' ball (0 : ℂ) (1 / 4) := fun y hy =>
    by_contra fun hc => hCT hy ⟨y, hc, rfl⟩
  have h0t : (0 : Space) ∈ ψ.target := hψ.2.1 (mem_closedBall_self (by norm_num))
  obtain ⟨p, hp⟩ : ψ.symm 0 ∈ range e₀ := hr.ge ((mem_frontier_iff_flat hψ.1
    (fun y hy => (hψ.2.2.1 y hy).1) (ψ.map_target h0t)).2
      (by rw [ψ.right_inv h0t]; simp [flat]))
  obtain ⟨c, hc, rfl⟩ := hin p (hp ▸ hC (ψ.map_target h0t))
  -- the disc about the centre
  set δ' : ℂ → S₀ := fun z => δ (c + ((3 / 4 : ℝ) : ℂ) * z)
  have hδ' : BP.IsDisc δ' ((fun z => c + ((3 / 4 : ℝ) : ℂ) * z) ⁻¹' O) :=
    HS.isDisc_comp_affine hδ c (by norm_num)
  have hcn : ‖c‖ < 1 / 4 := mem_ball_zero_iff.1 hc
  have hmap : ∀ z ∈ closedBall (0 : ℂ) 2, c + ((3 / 4 : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hδG' : Disjoint (δ' '' closedBall (0 : ℂ) 2)
      ((⋃ i, range (G i)) ∪ ⋃ i, range (H i)) := hδG.mono_left <| by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem δ (hmap z hz)
  have hin' : ∀ y, e₀ y ∈ C → y ∈ δ' '' ball (0 : ℂ) 1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hin y hy
    refine ⟨((4 / 3 : ℝ) : ℂ) * (z - c), ?_, congrArg δ ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_sub_le z c, mem_ball_zero_iff.1 hz]
    · push_cast
      ring
  obtain ⟨k', Q, comp', L₂, e', π, ξ, η, hst', hL', hQ, hgen, hξ, hη, hax, haxG, haxH⟩ :=
    hP.exists_clearedAxes hψ h₀ hG hH hGH hGnull hHnull hδ' (fun z hz => hO (hmap z hz))
      (by simpa [δ'] using hp) hδG' hC hin'
  exact Reaches.trans hst' hL' (hQ.reaches_of_clearedAxes (hk.trans hst'.le)
    (LeadsTo.surjective ((hst₀.trans hst).trans hst') hcomp) hgen hψ h₀ hS hG hH
    hGnull hHnull hCc.isClosed hC (fun x hx hxC => disjoint_left.1 hδG'
      (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
        (hin' x hxC)) hx)
    hξ hη hax haxG haxH)

end FloerAnalysis.Link

end
