/-
The annulus lemma for a region in the edge of a piece.
-/
import Canon.Bridge.Proofs.AnnulusLemma.AnyBand
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The annulus lemma for a region in the edge of a piece

A space with a left inverse into an edge set pulls open and injective parts of the edge back to
open and injective parts of its boundary, provided that the connected parts of the edge that meet it
lie in it. So a collared region in the edge gives one in the boundary of the piece, and the annulus
lemma gives an annulus from a band to it.

## Main results

* `Canon.exists_parallel_annulus_of_region`
-/

noncomputable section

open Set Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open AnnulusLemma (bandArc)
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] {ι : C(Y, M)} {ρ : M → Y} {F : Set M}

omit [ChartedSpace (EuclideanHalfSpace 3) Y] in
/-- An open part of the edge pulls back to an open part of the boundary. -/
theorem isOpen_preimage_boundary (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ ι y ∈ F) {A : Set M}
    (hA : IsOpen (Subtype.val ⁻¹' A : Set F)) :
    IsOpen (Subtype.val ⁻¹' (ι ⁻¹' A) : Set (manifoldBoundary 3 Y)) := by
  obtain ⟨U, hU, hUA⟩ := isOpen_induced_iff.1 hA
  convert hU.preimage (ι.continuous.comp continuous_subtype_val) using 1
  ext ⟨v, hv⟩
  exact (Set.ext_iff.1 hUA ⟨ι v, (hbd v).1 hv⟩).symm

omit [ChartedSpace (EuclideanHalfSpace 3) Y] in
/-- An injective part pulls back to an injective part. -/
theorem fundamentalGroup_map_injective_preimage (hρι : LeftInverse ρ ι)
    (hρ : ContinuousOn ρ (range ι)) {A : Set M}
    (hA : ∀ B ⊆ A, IsPreconnected B → (B ∩ range ι).Nonempty → B ⊆ range ι)
    (hinj : ∀ y : A, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) y)) (v : ↥(ι ⁻¹' A)) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(ι ⁻¹' A), Y)) v) := by
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  let qM : Path (⟨ι v, v.2⟩ : A) ⟨ι v, v.2⟩ :=
    ⟨⟨fun s => ⟨ι (q s), (q s).2⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have hnull : qmk qM = Path.Homotopic.Quotient.refl _ :=
    (fundamentalGroup_map_injective_iff _ _).1 (hinj ⟨ι v, v.2⟩) _ (by
      have := congrArg (fun z => Path.Homotopic.Quotient.map z ι) hq
      exact this)
  obtain ⟨G⟩ := Path.Homotopic.Quotient.eq.1 hnull
  have hG : ∀ w, (G w : M) ∈ range ι := fun w =>
    hA _ (range_subset_iff.2 fun v => (G v).2)
      (isPreconnected_range (continuous_subtype_val.comp G.continuous))
      ⟨ι v, ⟨(0, 0), by simp [G.apply_zero, qM]⟩, mem_range_self _⟩ (mem_range_self w)
  have hιρ : ∀ w, ι (ρ (G w)) = G w := fun w => by
    obtain ⟨y, hy⟩ := hG w
    rw [← hy, hρι]
  refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
  exact
    { toFun := fun w => ⟨ρ (G w), show ι (ρ (G w)) ∈ A by rw [hιρ]; exact (G w).2⟩
      continuous_toFun := (hρ.comp_continuous
        (continuous_subtype_val.comp G.continuous) hG).subtype_mk _
      map_zero_left := fun s => Subtype.ext (by simp [qM, hρι (q s : Y)])
      map_one_left := fun s => Subtype.ext (by simp [hρι (v : Y)])
      prop' := fun τ s hs => Subtype.ext (by
        have h := congrArg Subtype.val (G.prop' τ s hs)
        change ρ (G (τ, s) : M) = (q s : Y)
        rw [show (G (τ, s) : M) = _ from h]
        exact hρι _) }

variable [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y] [IsManifold (𝓡∂ 3) ∞ Y]

/-- **The annulus lemma for a region in the edge.** Only the elements of the abelian subgroup `A`
commensurate the core of the band `η`, and the loop `l` over the open part `R₀` of the collared
region `R` of the edge is carried to a non-zero power of the core. Then an annulus runs from the
band to over the neighbourhood `Rp` of `R`, and non-zero powers of its far rim and of `l` are
conjugate along a path there. -/
theorem exists_parallel_annulus_of_region [T2Space M] (hY : TorusTheorem.IsBoundedPiece Y)
    (hρι : LeftInverse ρ ι) (hρ : ContinuousOn ρ (range ι))
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ ι y ∈ F)
    (hsub : ∀ B ⊆ F, IsPreconnected B → (B ∩ range ι).Nonempty → B ⊆ range ι)
    (η : C(Circle × ℝ, Y)) (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 Y)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 Y)))
    (hord : ¬ IsOfFinOrder (AnnulusLemma.coreClass η))
    {R R₀ Rp : Set M} (hRc : IsCompact R) (hR₀ : R₀ ⊆ R) (hRRp : R ⊆ Rp) (hRpF : Rp ⊆ F)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set F)) (hR₀o : IsOpen (Subtype.val ⁻¹' R₀ : Set F))
    (hdisj : ∀ w, ι (η w) ∉ Rp)
    (hRpinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, M)) y))
    {κ : Type} {c : κ → Circle × ℝ → M} (hc : ∀ i, IsEmbedding (c i))
    (hcRp : ∀ i, range (c i) ⊆ Rp) (hco : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set F))
    (hcinj : ∀ i, Injective (FundamentalGroup.map (⟨c i, (hc i).continuous⟩ : C(Circle × ℝ, M))
      (1, 0)))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0)
    (hcov : ∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨ ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ F ⊆ R)
    (hRpc : ∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i))
    (hrim : ∀ y ∈ Rp, ∃ i, (connectedComponentIn Rp y ∩ range (c i)).Nonempty)
    {A : Subgroup (FundamentalGroup Y (η (1, 0)))} {b : FundamentalGroup Y (η (1, 0))}
    (haA : AnnulusLemma.coreClass η ∈ A) (hbA : b ∈ A)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = AnnulusLemma.coreClass η ^ i * b ^ j)
    (hb : (∃ ξ : Path (η (1, -1)) (η (1, 1)),
      (∀ u, ξ u ∈ manifoldBoundary 3 Y \ (ι ⁻¹' Rp ∪ η '' {z | z.2 = 0})) ∧
      b = FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk ξ)).trans
        (qmk (bandArc η 1)).symm)) ∨ b = 1)
    (hmal : ∀ (g : FundamentalGroup Y (η (1, 0))) (i j : ℤ), i ≠ 0 →
      g * AnnulusLemma.coreClass η ^ i * g⁻¹ = AnnulusLemma.coreClass η ^ j → g ∈ A)
    {y : Y} (l : Path y y) (hl : ∀ u, ι (l u) ∈ R₀) (β : Path (η (1, 0)) y) {m : ℤ} (hm : m ≠ 0)
    (hlβ : FundamentalGroup.fromPath (((qmk β).trans (qmk l)).trans (qmk β).symm) =
      AnnulusLemma.coreClass η ^ m) :
    ∃ (T : Set Y) (E : Circle × I ≃ₜ ↥T) (r : C(Circle, Y)) (ν : Path y (r 1)) (i j : ℤ),
      IsSmoothTwoSidedSurface T ∧ (∀ z, ∃ w, (E (z, 0) : Y) = η w) ∧
      (∀ q, (E q : Y) ∈ manifoldBoundary 3 Y ↔ q.2 = 0 ∨ q.2 = 1) ∧
      (∀ z, r z = E (z, 1)) ∧ (∀ z, ι (r z) ∈ Rp) ∧ (∀ u, ι (ν u) ∈ Rp) ∧ i ≠ 0 ∧ j ≠ 0 ∧
      FundamentalGroup.fromPath
          (((qmk ν).trans (Canon.curveClass r).toPath).trans (qmk ν).symm) ^ i =
        FundamentalGroup.fromPath (qmk l) ^ j := by
  have hιρ : ∀ q ∈ range ι, ι (ρ q) = q := by
    rintro _ ⟨y, rfl⟩
    rw [hρι]
  have hin : ∀ B ⊆ Rp, IsPreconnected B → (B ∩ range ι).Nonempty → B ⊆ range ι := fun B hB =>
    hsub B (hB.trans hRpF)
  have hmemκ : ∀ {i q}, q ∈ range (c i) → q ∈ range ι → range (c i) ⊆ range ι :=
    fun {i q} hqi hq => hin _ (hcRp i) (isPreconnected_range (hc i).continuous) ⟨q, hqi, hq⟩
  let c' : {i : κ // range (c i) ⊆ range ι} → Circle × ℝ → Y := fun i w => ρ (c i.1 w)
  have hιc : ∀ i w, ι (c' i w) = c i.1 w := fun i w => hιρ _ (i.2 (mem_range_self w))
  have hc' : ∀ i, IsEmbedding (c' i) := fun i => by
    refine IsEmbedding.of_comp (hρ.comp_continuous (hc i.1).continuous fun w =>
      i.2 (mem_range_self w)) ι.continuous ?_
    rw [show ι ∘ c' i = c i.1 from funext (hιc i)]
    exact hc i.1
  have hrange : ∀ i, range (c' i) = ι ⁻¹' range (c i.1) := fun i => by
    ext v
    exact ⟨fun ⟨w, hw⟩ => ⟨w, (hιc i w).symm.trans (congrArg ι hw)⟩,
      fun ⟨w, hw⟩ => ⟨w, by show ρ (c i.1 w) = v; rw [hw, hρι]⟩⟩
  obtain ⟨η', -, T, t, E, r, ν, i, j, -, hη'η, -, -, hT, -, hE0, hEB, hrE, hrR, hν, hi, hj, hij⟩ :=
    AnnulusLemma.exists_parallel_annulus_of_band hY η hη hηB hηo hord
      (R := ι ⁻¹' R) (R₀ := ι ⁻¹' R₀) (Rp := ι ⁻¹' Rp)
      ((hRc.isClosed.preimage ι.continuous).isCompact) (preimage_mono hRRp)
      (fun v hv => (hbd v).2 (hRpF hv)) (isOpen_preimage_boundary hbd hRpo)
      (Set.disjoint_left.2 fun _ ⟨w, hw⟩ hv => hdisj w (hw ▸ hv))
      (fundamentalGroup_map_injective_preimage hρι hρ hin hRpinj)
      (c := c') hc' (fun i => by rw [hrange]; exact preimage_mono (hcRp i.1))
      (fun i => by rw [hrange]; exact isOpen_preimage_boundary hbd (hco i.1))
      (fun i => fundamentalGroup_map_injective_of_comp (g := ι) (by
        have h := hcinj i.1
        rwa [show ι.comp (⟨c' i, (hc' i).continuous⟩ : C(Circle × ℝ, Y)) =
          ⟨c i.1, (hc i.1).continuous⟩ from ContinuousMap.ext (hιc i)]))
      (fun i w => by rw [mem_preimage, hιc]; exact hcR i.1 w)
      (fun v hv => (hcov _ hv).imp
        (fun ⟨i, hi⟩ => ⟨⟨i, hmemκ hi (mem_range_self v)⟩, by rw [hrange]; exact hi⟩)
        fun ⟨V, hV, hvV, hVR⟩ => ⟨ι ⁻¹' V, hV.preimage ι.continuous, hvV,
          fun w hw => hVR ⟨hw.1, (hbd w).1 hw.2⟩⟩)
      (fun v hv => (hRpc _ hv).imp id fun ⟨i, hi⟩ =>
        ⟨⟨i, hmemκ hi (mem_range_self v)⟩, by rw [hrange]; exact hi⟩)
      (fun v hv => by
        obtain ⟨i, q, hqC, hqi⟩ := hrim _ hv
        have hCι := hin _ (connectedComponentIn_subset Rp (ι v)) isPreconnected_connectedComponentIn
          ⟨ι v, mem_connectedComponentIn hv, mem_range_self v⟩
        refine ⟨⟨i, hmemκ hqi (hCι hqC)⟩, ρ q, ?_,
          by rw [hrange, mem_preimage, hιρ _ (hCι hqC)]; exact hqi⟩
        refine (isPreconnected_connectedComponentIn.image ρ (hρ.mono hCι)
          ).subset_connectedComponentIn ⟨ι v, mem_connectedComponentIn hv, hρι v⟩ ?_ ⟨q, hqC, rfl⟩
        rintro _ ⟨w, hw, rfl⟩
        show ι (ρ w) ∈ Rp
        rw [hιρ _ (hCι hw)]
        exact connectedComponentIn_subset _ _ hw)
      haA hbA hcomm hgen hb hmal (preimage_mono hR₀) (isOpen_preimage_boundary hbd hR₀o) l hl β
      hm hlβ
  refine ⟨T, E, r, ν, i, j, hT, fun z => ?_, hEB, hrE, hrR, hν, hi, hj, hij⟩
  obtain ⟨w, hw⟩ := hη'η (hE0 z ▸ mem_range_self _ : (E (z, 0) : Y) ∈ range η')
  exact ⟨w, hw.symm⟩

end Canon

end
