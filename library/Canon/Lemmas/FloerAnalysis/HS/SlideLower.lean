/-
Lower circles with tips about the basepoints, in general position to given curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Lower circles with tips

The lower circles of a diagram can be moved, away from a finite set that holds the basepoints,
so that they are transverse to finitely many given curves, miss finitely many given points, and
so that for every circle and each sign a path from a basepoint to one of finitely many tips stays
off a given closed set without basepoints and crosses this circle alone, with that sign.

## Main results

* `FloerAnalysis.HS.exists_tipped_lower`: the moved circles.
-/

noncomputable section

open Set Function Filter Topology Manifold3
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.HS

/-- **Fingers and a translation give lower circles with tips.** -/
theorem exists_tipped_lower (D : PointedDiagram) {K : Set D.Surface} (hKf : K.Finite)
    (hw : range D.w ⊆ K) (hK : Disjoint K (circleSet D.lower)) {C : Set D.Surface}
    (hC : IsClosed C) (hCw : Disjoint (range D.w) C) {ι : Type*} [Finite ι]
    {c : ι → Circle → D.Surface} (hc : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c j))
    {X : Set D.Surface} (hX : X.Finite) :
    ∃ (a : Fin D.d → Circle → D.Surface) (Q : Set D.Surface), IsDiagramFamily D a ∧
      IsSmoothCircleIsotopy K D.lower a ∧
      (∀ i j s t, a i s = c j t → (conj (velocity (a i) s) * velocity (c j) t).im ≠ 0) ∧
      Disjoint X (circleSet a) ∧ Q.Finite ∧ Disjoint Q C ∧
      ∃ F : CutFamily D.Surface (Fin D.d), F.union = circleSet a ∧ Disjoint Q F.union ∧
        ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ m, ∃ y ∈ Q, ∃ γ : Path (D.w m) y, (∀ t, γ t ∉ C) ∧
          crossing (F.isCut i) γ = e ∧ ∀ l, l ≠ i → crossing (F.isCut l) γ = 0 := by
  have : LocallyPathConnectedSpace D.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have : Finite X := hX.to_subtype
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hlow := isDiagramFamily_lower D
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hlow.isSmoothEmbedding hlow.disjoint
  have hFu : F.union = circleSet D.lower := iUnion_congr hF
  have hjoin : ∀ x, x ∉ F.union → ∃ y ∈ range D.w, JoinedIn F.unionᶜ y x := by
    intro x hx
    have ho : IsOpen F.unionᶜ := F.isClosed_union.isOpen_compl
    rw [hFu] at hx ho ⊢
    obtain ⟨y, hy, hyx⟩ := hlow.exists_mem x hx
    exact ⟨y, hy, (((ho.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn y hyx x
      (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _)⟩
  obtain ⟨A, Q, hQf, -, hQF, htips⟩ := exists_fingers (I := 𝓘(ℝ, ℂ)) hE F hw hKf
    (hFu ▸ hK) hjoin (U := fun _ => Cᶜ) fun x hx => ⟨hC.isOpen_compl, disjoint_left.1 hCw hx⟩
  -- the fingered circles
  set a₁ : Fin D.d → Circle → D.Surface := fun i u => A.map 1 (D.lower i u) with ha₁
  have hF₁ : (F.comap (A.back 1)).union = circleSet a₁ := by
    rw [F.union_comap, hFu]
    ext x
    simp only [circleSet, mem_preimage, mem_iUnion, mem_range, ha₁]
    refine exists_congr fun i => exists_congr fun u => ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, A.map_back_one]
    · rw [← h, A.back_one_map]
  have hemb : ∀ (t : ℝ) i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => A.map t (D.lower i u) :=
    fun t i => (hlow.isSmoothEmbedding i).diffeomorph_comp (A.map t)
  have hdis : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => A.map t (D.lower i u))
      (range fun u => A.map t (D.lower j u)) := fun t i j hij => by
    simp only [range_comp' (A.map t)]
    exact disjoint_image_of_injective (A.map t).injective (hlow.disjoint hij)
  have hiso₁ : IsSmoothCircleIsotopy K D.lower a₁ := by
    refine ⟨fun i p => A.map p.1 (D.lower i p.2), fun i => A.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hlow.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [A.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨hemb t i, disjoint_left.2 ?_⟩, hdis t⟩⟩
    rintro _ ⟨u, rfl⟩ hP
    have := (A.map t).injective (A.map_eq_self t _ hP)
    exact disjoint_left.1 hK (this ▸ hP) (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hKQ : IsClosed (K ∪ Q) := (hKf.union hQf).isClosed
  have ha₁KQ : ∀ i, Disjoint (range (a₁ i)) (K ∪ Q) := fun i => by
    have h : Disjoint (K ∪ Q) (circleSet a₁) :=
      disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, hF₁ ▸ hQF⟩
    exact (h.mono_right (subset_iUnion (fun i => range (a₁ i)) i)).symm
  -- the translate
  obtain ⟨a, -, haemb, hadis, -, hiso₂, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    (hemb 1) (hdis 1) hKQ ha₁KQ (b := Sum.elim c fun (x : X) (_ : Circle) => (x : D.Surface))
    fun j => by
      rcases j with j | x
      exacts [hc j, contMDiff_const]
  obtain ⟨g, hg, hg0, hfix, hrange⟩ := exists_homeomorphs_of_isotopy hKQ hiso₂
  have hfixQ : ∀ y ∈ Q, ∀ t, g t y = y := fun y hy => hfix y (Or.inr hy)
  have hu : ((F.comap (A.back 1)).comap (g 1)).union = circleSet a := by
    rw [CutFamily.union_comap, hF₁, circleSet, circleSet, ← sUnion_range (fun i => range (a i)),
      show (fun i => range (a i)) = range ∘ a from rfl, ← hrange, sUnion_range, preimage_iUnion]
  refine ⟨a, Q ∩ Cᶜ, hlow.move hKf.isClosed hw (MOV.isSmoothCircleIsotopy_trans hiso₁
    (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)) haemb hadis,
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left),
    fun i j => hcr i (Sum.inl j), disjoint_left.2 fun x hx hxa => ?_, hQf.inter_of_left _,
    disjoint_left.2 fun _ h => h.2, (F.comap (A.back 1)).comap (g 1), hu,
    disjoint_left.2 fun x hx hxF => ?_, fun i e he => ?_⟩
  · obtain ⟨k, u, rfl⟩ : ∃ k u, a k u = x := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxa
      exact ⟨k, hk⟩
    exact hcr k (Sum.inr ⟨_, hx⟩) u u rfl (by simp [velocity])
  · rw [CutFamily.union_comap, mem_preimage, hfixQ x hx.1] at hxF
    exact disjoint_left.1 hQF hx.1 hxF
  · obtain ⟨_, ⟨m, rfl⟩, y, hy, hyC, γ, hγ, hi, hl⟩ := htips i e he
    have hkeep : ∀ l, crossing (((F.comap (A.back 1)).comap (g 1)).isCut l) γ =
        crossing ((F.comap (A.back 1)).isCut l) γ := fun l =>
      crossing_comp_eq_self hg hg0 ((F.comap (A.back 1)).isCut l)
        (fun t => hfix _ (Or.inl (hw (mem_range_self m))) t) (hfixQ y hy) γ
    exact ⟨m, y, ⟨hy, hyC⟩, γ, hγ, (hkeep i).trans hi, fun l h => (hkeep l).trans (hl l h)⟩

end FloerAnalysis.HS
