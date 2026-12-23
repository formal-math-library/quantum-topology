/-
The smooth band of a wall.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.BandRegular
import Canon.DefectTQFT.RTDefect.Proofs.Marks.SheetBand
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The smooth band of a wall

An isotopy which rests on the boundary carries a wall to the middle of a smooth band over an
compact surface; near the boundary the band is the product of the annuli with the depth.

## Main results

* `FieldTheoryResults.RTDefect.IsEndFlat.exists_smoothBand`
-/

open Set Filter Function Topology TopologicalSpace BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M N : ClosedOrientedManifold 2} {ι ι' : Type*} {V : BordismB M N}
  {e : ι → Circle × ℝ → M.carrier} {e' : ι' → Circle × ℝ → N.carrier}
  [Finite ι] [Finite ι'] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace ι']
  [DiscreteTopology ι'] {S F : Set V.carrier} {ε : ℝ}

/-- **The smooth band of a wall**: after an isotopy resting on the boundary the wall is the middle
of a smooth band over a compact surface, with collars at the boundary over which the band is the
product of the annuli with the depth. -/
theorem IsEndFlat.exists_smoothBand (h : IsEndFlat V e e' S F ε)
    (he : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e a))
    (he' : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e' a))
    (hei : Injective fun p : ι × (Circle × ℝ) => e p.1 p.2)
    (hei' : Injective fun p : ι' × (Circle × ℝ) => e' p.1 p.2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CompactSpace L)
      (_ : ChartedSpace (EuclideanHalfSpace 2) L) (_ : IsManifold (𝓡∂ 2) ∞ L)
      (b : L × ℝ → V.carrier)
      (rim : ι ⊕ ι' → EuclideanHalfSpace 1 × Circle → L) (T : V.carrier ≃ₜ V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) T ∧
      IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ b ∧
      Injective b ∧
      (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (rim i)) ∧
      (Injective fun p : Σ _ : ι ⊕ ι', EuclideanHalfSpace 1 × Circle => rim p.1 p.2) ∧
      (∀ x ∈ (𝓡∂ 2).boundary L, ∃ i z, rim i (Manifold.halfLineMk 0, z) = x) ∧
      (∃ δ > (0 : ℝ), ∀ i (u : EuclideanHalfSpace 1), Manifold.halfLineCoord u < δ → ∀ z r,
        b (rim i (u, z), r) = endBand V e e' (u, (i, z), r)) ∧
      T '' S = (range fun x => b (x, 0)) ∧
      ∀ x, (∀ᶠ r in 𝓝[>] (0 : ℝ), T.symm (b (x, r)) ∈ F) ∧
        ∀ᶠ r in 𝓝[<] (0 : ℝ), T.symm (b (x, r)) ∉ F := by
  classical
  have hε := h.pos
  obtain ⟨L, _, _, _, _, _, B, η, O, hB, hη, hηi, hbd, hprod, hO, hbdO, hreg, hmid, hfront⟩ :=
    h.exists_sheetBand he he' hei hei'
  have hcl : IsClosed ((𝓡∂ 2).boundary L) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := L) (n := ∞) (by simp)
  obtain ⟨O₀, hO₀, hbd₀, hO₀O, T, hT, hTreg⟩ :=
    exists_regular_bandRel (N := V.carrier) hB hO hbdO fun x hx r _ => hreg x hx r
  obtain ⟨O₁, hO₁, hbd₁, hO₁O₀⟩ := normal_exists_closure_subset hcl hO₀ hbd₀
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := (⊤ : ℕ∞))
    isClosed_closure hO₀.isClosed_compl
    (disjoint_left.2 fun x (hx : x ∈ closure O₁) h' => h' (hO₁O₀ hx))
  have hTfix : ∀ x ∈ O₀, ∀ r, T (B (x, r)) = B (x, r) := by
    obtain ⟨G, -, -, hG1, hGfix⟩ := hT
    intro x hx r
    have := hGfix 1 (B (x, r)) (.inr ⟨(x, r), ⟨hx, mem_univ _⟩, rfl⟩)
    rw [hG1] at this
    exact congrArg Prod.snd this
  let sq : L × ℝ → L × ℝ := fun p => (p.1, squeeze (χ p.1) p.2)
  let b : L × ℝ → V.carrier := T ∘ B ∘ sq
  have hTB : ∀ x s, (x ∈ O₀ ∨ |s| ≤ 1) →
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (T ∘ B) (x, s) := by
    intro x s hs
    by_cases hx : x ∈ O₀
    · refine (hreg x (hO₀O hx) s).congr_of_eventuallyEq ?_
      filter_upwards [(hO₀.preimage continuous_fst).mem_nhds (show (x, s).1 ∈ O₀ from hx)] with p hp
      exact hTfix p.1 hp p.2
    · exact hTreg x s (abs_le.1 (hs.resolve_left hx))
  have hbd' : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ b := fun p => by
    refine (isLocalDiffeomorph_squeeze χ.contMDiff (fun y => (hχI y).1) p).comp (𝓡∂ (2 + 1))
      V.carrier (hTB p.1 _ ?_)
    by_cases hx : p.1 ∈ O₀
    · exact .inl hx
    · refine .inr (abs_squeeze_lt one_pos ?_ p.2).le
      rw [show χ p.1 = 1 from hχ1 hx]
      simp
  have hbinj : Injective b := T.injective.comp (hB.injective.comp
    (isOpenEmbedding_squeeze χ.contMDiff.continuous fun y => (hχI y).1).injective)
  -- the collars, cut short
  let θ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
    Manifold.halfLineMap (SmoothReparam.shrink (ε / 2))
  have hθ : ∀ u, Manifold.halfLineCoord (θ u) = SmoothReparam.shrink (ε / 2) (Manifold.halfLineCoord u) :=
    fun u => Manifold.halfLineCoord_map
      (SmoothReparam.shrink_nonneg (by linarith) (Manifold.halfLineCoord_nonneg u))
  have hθlt : ∀ u, Manifold.halfLineCoord (θ u) < ε / 2 := fun u =>
    hθ u ▸ SmoothReparam.shrink_lt (by linarith) _
  let rim : ι ⊕ ι' → EuclideanHalfSpace 1 × Circle → L := fun i q => η i (Prod.map θ id q)
  have hrim : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (rim i) := fun i q =>
    (Manifold.isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink _)
      (SmoothReparam.deriv_shrink_pos (by linarith)) (SmoothReparam.shrink_zero (by linarith)) q
      ).comp (𝓡∂ 2) L (hη i (Prod.map θ id q) (hθlt _))
  have hδi : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u z, Manifold.halfLineCoord u < δ →
      rim i (u, z) ∈ O₁ := fun i => by
    obtain ⟨δ, hδ, hδm⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
      (hO₁.preimage (hrim i).contMDiff.continuous) fun z => hbd₁ (by
        have hd := hrim i (Manifold.halfLineMk 0, z)
        refine (hd.isBoundaryPoint_iff (by simp)).1 ?_
        show (Manifold.halfLineMk 0, z) ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary
          (EuclideanHalfSpace 1 × Circle)
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        refine ⟨?_, mem_univ _⟩
        show Manifold.halfLineMk 0 ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1)
        show (𝓡∂ 1).IsBoundaryPoint (Manifold.halfLineMk 0)
        rw [(𝓡∂ 1).isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
        simp [extChartAt, Manifold.halfLineMk, modelWithCornersEuclideanHalfSpace, chartAt_self_eq])
    exact eventually_nhdsWithin_of_eventually_nhds <| (eventually_lt_nhds hδ).mono
      fun δ' hδ' u z hu => hδm (u, z) (hu.trans hδ')
  obtain ⟨δ, hδall, hδpos, hδε⟩ := ((Filter.eventually_all.2 hδi).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 24 by linarith))).exists
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, rim,
    T, hT.mono subset_union_left, hbd', hbinj, hrim, ?_, fun x hx => ?_,
    ⟨min δ (ε / 8), lt_min hδpos (by linarith), fun i u hu z r => ?_⟩, ?_, fun x => ?_⟩
  · rintro ⟨i, u, z⟩ ⟨j, w, z'⟩ e₁
    obtain ⟨rfl, e₂⟩ := hηi i j (θ u, z) (θ w, z') (hθlt u) (hθlt w) e₁
    obtain ⟨e₃, rfl⟩ := Prod.ext_iff.1 e₂
    rw [Manifold.injective_halfLineMap (SmoothReparam.strictMono_shrink (by linarith))
      (SmoothReparam.shrink_zero (by linarith)) e₃]
  · obtain ⟨i, z, e₁⟩ := hbd x hx
    refine ⟨i, z, ?_⟩
    show η i (θ (Manifold.halfLineMk 0), z) = x
    rw [show θ (Manifold.halfLineMk 0) = Manifold.halfLineMk 0 from Manifold.halfLineMap_eq_self
      (by simp [SmoothReparam.shrink_zero (show (0 : ℝ) < ε / 2 by linarith)]), e₁]
  · have hu' : Manifold.halfLineCoord u < δ := lt_of_lt_of_le hu (min_le_left _ _)
    have h1 : rim i (u, z) ∈ O₁ := hδall i u z hu'
    have h0 : χ (rim i (u, z)) = 0 := hχ0 (subset_closure h1)
    show T (B (rim i (u, z), squeeze (χ (rim i (u, z))) r)) = _
    rw [h0, squeeze_zero_left, hTfix _ (hO₁O₀ (subset_closure h1))]
    show B (η i (θ u, z), r) = _
    rw [show θ u = u from Manifold.halfLineMap_eq_self
      (SmoothReparam.shrink_of_le (by linarith) (by linarith [hu.trans_le (min_le_right δ (ε / 8))]))]
    exact hprod i u z r (by linarith)
  · rw [← hmid, ← range_comp]
    refine congrArg range (funext fun x => ?_)
    show T (B (x, 0)) = T (B (x, squeeze (χ x) 0))
    rw [squeeze_zero_right]
  · obtain ⟨hp, hn⟩ := hfront x
    constructor
    · filter_upwards [(tendsto_squeeze_nhdsWithin (hχI x).1).1.eventually hp] with r hr
      show T.symm (T (B (sq (x, r)))) ∈ F
      rwa [T.symm_apply_apply]
    · filter_upwards [(tendsto_squeeze_nhdsWithin (hχI x).1).2.eventually hn] with r hr
      show T.symm (T (B (sq (x, r)))) ∉ F
      rwa [T.symm_apply_apply]

end FieldTheoryResults.RTDefect

end
