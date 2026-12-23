/-
Placed links squeezed onto their axes, and unique up to isotopy.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SqueezeSide
import Canon.Lemmas.Knot.CompactCarrier
import Canon.Lemmas.Knot.Reparam
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Squeezing a placed link

When every component crosses the surface, a placed link with axes is isotopic to a placed one
whose arcs have normal charts in disjoint neighbourhoods of the axes, so it lies, with homotopies
to the axes, in any open set about them.  Two links placed for one diagram are squeezed into the
same neighbourhoods, where arc after arc is carried onto the other: then they differ by an
orientation preserving change of parameters.

## Main results

* `FloerAnalysis.Link.isotopicB_of_range_subset`: links with one oriented image.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_squeezed`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.isotopicB`.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ}

/-- Links with one image are isotopic when no component of one runs backwards along the other. -/
theorem isotopicB_of_range_subset (L L' : Knot.Link (𝓡 3) M.carrier r)
    (hr : ∀ c, range (L' c) ⊆ range (L c))
    (hdir : ∀ c (φ : ℝ → ℝ), Continuous φ → StrictAnti φ → (∀ t, L' c t = L c (φ t)) → False) :
    L.IsotopicB L' := by
  obtain ⟨N, g, hg, hemb, hgd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M.carrier)
  set K := L.map g hg hemb.injective hgd
  set K' := L'.map g hg hemb.injective hgd
  have hrange : ∀ c, range (K' c) ⊆ range (K c) := by
    rintro c _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hr c ⟨t, rfl⟩
    exact ⟨s, congrArg g hs⟩
  have hex : ∀ c, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, K' c t = K c (φ t) := by
    intro c
    obtain ⟨φ, hφ, hφK⟩ := _root_.Knot.Link.exists_contDiff_lift_of_range_subset (K.contDiff c)
      (K.periodic c) (K.deriv_ne_zero c) (fun _ _ h => (K.injective h).2) (K'.contDiff c) (hrange c)
    have hchain : ∀ s, deriv (K' c) s = deriv φ s • deriv (K c) (φ s) := fun s => by
      rw [show (K' c : ℝ → _) = K c ∘ φ from funext hφK]
      exact ((((K.contDiff c).differentiable (by simp)).differentiableAt.hasDerivAt).scomp s
        ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
    have hne : ∀ s, deriv φ s ≠ 0 := fun s h0 =>
      K'.deriv_ne_zero c s (by rw [hchain, h0, zero_smul])
    have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hpos : 0 < deriv φ 0 := by
      by_contra! hle
      refine hdir c φ hφ.continuous (strictAnti_of_deriv_neg fun s => ?_)
        fun t => hemb.injective (hφK t)
      by_contra! hs
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := s) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc (deriv φ 0) (deriv φ s) from Icc_subset_uIcc ⟨hle, hs⟩)
      exact hne x hx
    exact _root_.Knot.Link.exists_reparam_of_range_subset (K.contDiff c) (K.periodic c)
      (K.deriv_ne_zero c) (fun _ _ h => (K.injective h).2) (K'.contDiff c) (K'.periodic c)
      (K'.deriv_ne_zero c)
      (fun _ _ h => (K'.injective h).2) (hrange c) ⟨0, φ 0, hφK 0, _, hpos, hchain 0⟩
  choose φ hφ hpos hper hφK using hex
  exact Knot.Link.isotopic_of_reparam φ hφ hpos hper fun c t => hemb.injective (hφK c t)

namespace LinkPointed

variable {P : LinkPointed k} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {U : Set M.carrier} {e : P.D.Surface → M.carrier} {T : Canon.ClosedOrientedManifold 2}
  {u : T.carrier × ℝ → M.carrier} {d : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier}
  {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}

/-- A side of the crossing pairs `z i`, `w i`. -/
theorem IsPlacedFor.isSideSetting_lower (h : P.IsPlacedFor L comp U e)
    (hu : Bridge.IsSideBicollar (closure U) u) (hlev : ∀ x, u (d x, 0) = e x) :
    P.IsSideSetting U e (closure U) u d P.z P.w := by
  refine ⟨hu, hlev, fun Φ hΦ => ?_, h.isEmbedding.injective, h.z_injective, P.w_injective,
    fun i j => (h.w_ne_z j i).symm⟩
  have hfix : ∀ q ∉ U, Φ q = q := fun q hq => hΦ q fun hi => by
    obtain ⟨x, rfl⟩ := h.range_eq.ge ⟨interior_subset hi, fun hU => hq (interior_subset hU)⟩
    exact (h.notMem_interior x).1 hi
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    by_contra hout
    exact hout ((Φ.injective (hfix _ hout)).symm ▸ hq)
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := Φ.surjective q
    by_contra hout
    exact hout ⟨p, by_contra fun hp => hp (hfix p hp ▸ hq), rfl⟩

/-- The other side, of the crossing pairs `w i`, `z (π i)`. -/
theorem IsPlacedFor.isSideSetting_upper (h : P.IsPlacedFor L comp U e)
    (hu : Bridge.IsSideBicollar Uᶜ fun q => u (q.1, -q.2)) (hlev : ∀ x, u (d x, 0) = e x) :
    P.IsSideSetting U e Uᶜ (fun q => u (q.1, -q.2)) d P.w (P.z ∘ π) := by
  refine ⟨hu, fun x => by simpa using hlev x, fun Φ hΦ => ?_, h.isEmbedding.injective,
    P.w_injective, h.z_injective.comp π.injective, fun i j => h.w_ne_z i (π j)⟩
  have hfix : ∀ q ∈ U, Φ q = q := fun q hq => hΦ q fun hi => interior_subset hi hq
  exact (image_congr hfix).trans (image_id' U)

/-- A straight crossing is one of the reversed collar. -/
theorem isStraightened_reverse {L₁ : Knot.Link (𝓡 3) M.carrier r}
    (h : IsStraightened L₁ e u d) : IsStraightened L₁ e (fun q => u (q.1, -q.2)) d :=
  fun c x hx => (h c x hx).reverse

/-- A link moved within one side keeps an arc outside the interior of that side. -/
theorem IsMovedWithin.arcSet_eq {A : Set M.carrier} {v : T.carrier × ℝ → M.carrier}
    {L' : Knot.Link (𝓡 3) M.carrier r} (h : P.IsMovedWithin comp U e A v d L L')
    {B : Set M.carrier} {θ θ' : Fin k → ℝ} (hB : Disjoint B (interior A)) {i : Fin k}
    (hi : arcSet L comp θ θ' i ⊆ B) : arcSet L' comp θ θ' i = arcSet L comp θ θ' i :=
  image_congr fun _ hs => h.eq_off _ _ fun hm =>
    disjoint_left.1 hB (hi (mem_image_of_mem _ hs)) hm

/-- A link moved within one side keeps the arcs of another. -/
theorem IsMovedWithin.isArcSide_other {A B : Set M.carrier} {v : T.carrier × ℝ → M.carrier}
    {L' : Knot.Link (𝓡 3) M.carrier r} (h : P.IsMovedWithin comp U e A v d L L')
    {x y : Fin k → P.D.Surface} {θ θ' : Fin k → ℝ} (ha : IsArcSide L comp e B x y θ θ')
    (hB : Disjoint B (interior A)) (heB : ∀ p, e p ∈ B) :
    IsArcSide L' comp e B x y θ θ' :=
  ⟨ha.lt, fun i => (h.eq_off _ _ (ha.left i ▸ disjoint_left.1 hB (heB _))).trans (ha.left i),
    fun i => (h.eq_off _ _ (ha.right i ▸ disjoint_left.1 hB (heB _))).trans (ha.right i),
    fun i s hs =>
      (h.eq_off _ _ (disjoint_left.1 hB (interior_subset (ha.mem i s hs)))).symm ▸ ha.mem i s hs⟩

/-- The closed sides and the interiors of the other ones are disjoint. -/
theorem IsPlacedFor.disjoint_sides (h : P.IsPlacedFor L comp U e) :
    Disjoint Uᶜ (interior (closure U)) ∧ Disjoint (closure U) (interior Uᶜ) := by
  refine ⟨disjoint_left.2 fun q hq hi => ?_, by
    rw [interior_compl]; exact disjoint_compl_right⟩
  obtain ⟨x, rfl⟩ := h.range_eq.ge ⟨interior_subset hi, fun hU => hq (interior_subset hU)⟩
  exact (h.notMem_interior x).1 hi

/-- Charts of all arcs about the axes, over fixed planes. -/
theorem IsPlacedFor.exists_chartedLink (h : P.IsPlacedFor L comp U e)
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    (hu : Bridge.IsSideBicollar (closure U) u)
    (hu' : Bridge.IsSideBicollar Uᶜ fun q => u (q.1, -q.2)) (hlev : ∀ x, u (d x, 0) = e x)
    {σ τ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier}
    (hσ : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (σ i))
    (hσi : ∀ i, Injective (σ i)) (hσξ : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, σ i !₂[s, 0] = d (ξ i s))
    (hτ : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (τ i)) (hτi : ∀ i, Injective (τ i))
    (hτη : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, τ i !₂[s, 0] = d (η i s))
    {V V' : Fin k → Set M.carrier} (hV : ∀ i, IsOpen (V i)) (hV' : ∀ i, IsOpen (V' i))
    (hξV : ∀ i, e '' (ξ i '' axisSeg) ⊆ V i) (hηV : ∀ i, e '' (η i '' axisSeg) ⊆ V' i) :
    ∃ (L₁ : Knot.Link (𝓡 3) M.carrier r) (θ θ' φ φ' : Fin k → ℝ),
      L.IsotopicB L₁ ∧ P.IsPlacedFor L₁ comp U e ∧ IsStraightened L₁ e u d ∧
      IsArcSide L₁ comp e (closure U) P.z P.w θ θ' ∧
      IsArcSide L₁ comp e Uᶜ P.w (P.z ∘ π) φ φ' ∧
      (∀ i, HasChartWithin u (closure U) (σ i) (V i) (arcSet L₁ comp θ θ' i)) ∧
      ∀ i, HasChartWithin (fun q => u (q.1, -q.2)) Uᶜ (τ i) (V' i) (arcSet L₁ comp φ φ' i) := by
  obtain ⟨L₀, hiso, hpl, hst⟩ := h.exists_straightened hu hu' hlev
  obtain ⟨θ, θ', hθ⟩ := hpl.exists_lowerArcs
  obtain ⟨φ, φ', hφ⟩ := hpl.exists_upperArcs hη
  obtain ⟨hd₁, hd₂⟩ := h.disjoint_sides
  have hS := h.isSideSetting_lower hu hlev
  obtain ⟨L₂, hm₂, hc₂⟩ := hS.exists_squeezed hpl hst hθ hξ.left hξ.right hσ hσi hσξ hV hξV
    fun L' hp ha => hp.lowerAxis_shadow hξ ha
  have hθ₂ := hS.isArcSide hθ hm₂
  have hφ₂ := hm₂.isArcSide_other hφ hd₁ fun p => (h.mem_sides p).2
  obtain ⟨L₃, hm₃, hc₃⟩ := (h.isSideSetting_upper (π := π) hu' hlev).exists_squeezed hm₂.placed
    (isStraightened_reverse hm₂.straight) hφ₂ hη.left hη.right hτ hτi hτη hV' hηV
    fun L' hp ha => hp.upperAxis_shadow hη ha
  refine ⟨L₃, θ, θ', φ, φ', hiso.trans (hm₂.isotopic.trans hm₃.isotopic), hm₃.placed, ?_,
    hm₃.isArcSide_other hθ₂ hd₂ fun p => (h.mem_sides p).1,
    (h.isSideSetting_upper (π := π) hu' hlev).isArcSide hφ₂ hm₃, fun i => ?_, hc₃⟩
  · intro c x hx
    simpa using (hm₃.straight c x hx).reverse
  · rw [hm₃.arcSet_eq hd₂ (hθ₂.arcSet_subset (fun p => (h.mem_sides p).1) i)]
    exact hc₂ i

/-- A point of the link in a closed side is on one of its arcs. -/
theorem IsPlacedFor.mem_arcSet_of_mem (h : P.IsPlacedFor L comp U e) (hcomp : Surjective comp)
    {θ θ' φ φ' : Fin k → ℝ} (hl : IsArcSide L comp e (closure U) P.z P.w θ θ')
    (hup : IsArcSide L comp e Uᶜ P.w (P.z ∘ π) φ φ') {q : M.carrier} (hq : q ∈ L.carrier) :
    (q ∈ closure U → ∃ i, q ∈ arcSet L comp θ θ' i) ∧
      (q ∈ Uᶜ → ∃ i, q ∈ arcSet L comp φ φ' i) := by
  obtain ⟨hd₁, hd₂⟩ := h.disjoint_sides
  have hmem : ∀ {S : Type} {A : Set M.carrier} {f : S → M.carrier} {x y : Fin k → S}
      {α β : Fin k → ℝ}, IsArcSide L comp f A x y α β →
      ∀ i, f (x i) ∈ arcSet L comp α β i ∧ f (y i) ∈ arcSet L comp α β i :=
    fun ha i => ⟨⟨_, left_mem_Icc.2 (ha.lt i).le, ha.left i⟩,
      ⟨_, right_mem_Icc.2 (ha.lt i).le, ha.right i⟩⟩
  rcases h.carrier_subset_arcs hcomp hl hup hq with hq' | hq' <;>
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq' <;>
    refine ⟨fun hside => ?_, fun hside => ?_⟩
  · exact ⟨i, s, hs, rfl⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · refine ⟨π.symm i, ?_⟩
      rw [hl.left]
      simpa using (hmem hup (π.symm i)).2
    · exact ⟨i, hl.right i ▸ (hmem hup i).1⟩
    · exact absurd (hl.mem i s hs) (disjoint_left.1 hd₁ hside)
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · exact ⟨i, hup.left i ▸ (hmem hl i).2⟩
    · exact ⟨π i, hup.right i ▸ (hmem hl (π i)).1⟩
    · exact absurd (hup.mem i s hs) (disjoint_left.1 hd₂ hside)
  · exact ⟨i, s, hs, rfl⟩

/-- Disjoint axes in the manifold have disjoint open neighbourhoods inside an open set. -/
theorem exists_axisNeighbourhoods (he : IsEmbedding e) {x y : Fin k → P.D.Surface}
    {A : Set P.D.Surface} {ζ : Fin k → ℂ → P.D.Surface} (hζ : IsAxes x y A ζ) {W : Set M.carrier}
    (hW : IsOpen W) (hWζ : e '' axisSet ζ ⊆ W) :
    ∃ V : Fin k → Set M.carrier, (∀ i, IsOpen (V i)) ∧ (∀ i, e '' (ζ i '' axisSeg) ⊆ V i) ∧
      (∀ i, V i ⊆ W) ∧ Pairwise fun i j => Disjoint (V i) (V j) := by
  obtain ⟨V, hV, hVd⟩ := Canon.exists_pairwise_disjoint_open
    (K := fun i => e '' (ζ i '' axisSeg))
    (fun i => by
      obtain ⟨O, hO, hsub⟩ := hζ.isDisc i
      exact ((isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
        (hO.contMDiffOn.continuousOn.mono hsub)).image he.continuous)
    fun i j hij => (disjoint_image_iff he.injective).2 (hζ.disjoint hij)
  exact ⟨fun i => V i ∩ W, fun i => (hV i).1.inter hW,
    fun i => subset_inter (hV i).2 ((image_mono (subset_iUnion _ i)).trans hWζ),
    fun i => inter_subset_right, fun i j hij => (hVd hij).mono inter_subset_left inter_subset_left⟩

/-- The shadows of charted arcs within the neighbourhoods. -/
private theorem hasShadow_of_chart {A W : Set M.carrier} {v : T.carrier × ℝ → M.carrier}
    {x y : Fin k → P.D.Surface} {Γ : Set P.D.Surface} {ζ : Fin k → ℂ → P.D.Surface}
    {θ θ' : Fin k → ℝ} {σ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier}
    {V : Fin k → Set M.carrier}
    (hζ : IsAxes x y Γ ζ) (ha : IsArcSide L comp e A x y θ θ') (hlev : ∀ p, v (d p, 0) = e p)
    (hσζ : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, σ i !₂[s, 0] = d (ζ i s))
    (hc : ∀ i, HasChartWithin v A (σ i) (V i) (arcSet L comp θ θ' i))
    (hVd : Pairwise fun i j => Disjoint (V i) (V j)) (hVW : ∀ i, V i ⊆ W)
    (hcov : ∀ q ∈ L.carrier, q ∈ A → ∃ i, q ∈ arcSet L comp θ θ' i) (i : Fin k) :
    BP.HasShadow (L.toCircle (comp i)) (A ∩ offOthers L (comp i) ∩ W) e Γ (θ i) (θ' i) := by
  obtain ⟨ε, ψ, hψ, hψV⟩ := hc i
  set β : ℝ → M.carrier := fun s => L (comp i) ((1 - s) * θ i + s * θ' i)
  have hβ : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ arcSet L comp θ θ' i := fun s hs =>
    ⟨_, ⟨by nlinarith [hs.1, ha.lt i], by nlinarith [hs.2, ha.lt i]⟩, rfl⟩
  have harc : ∀ q ∈ L.carrier, q ∈ A → q ∈ range ψ → q ∈ arcSet L comp θ θ' i := by
    intro q hq hqA hqψ
    obtain ⟨j, hj⟩ := hcov q hq hqA
    obtain ⟨ε', ψ', hψ', hψ'V⟩ := hc j
    by_contra hne
    have hij : i ≠ j := fun e => hne (e ▸ hj)
    exact disjoint_left.1 (hVd hij) (hψV hqψ)
      (hψ'V (by rw [← hψ'.image_eq] at hj; exact image_subset_range _ _ hj))
  have hsub : arcSet L comp θ θ' i ⊆ range (L.toCircle (comp i)) := by
    rintro _ ⟨s, -, rfl⟩
    exact ⟨Circle.exp s, L.toCircle_exp _ _⟩
  have hsh := (hψ.isAvoidingHomotopic (β := β)
    ((L.contMDiff _).continuous.comp_continuousOn (by fun_prop)) hβ
    (by
      rw [hσζ i _ (left_mem_Icc.2 (by norm_num)), hlev]
      simp [β, ha.left, hζ.left])
    (by
      rw [hσζ i _ (right_mem_Icc.2 (by norm_num)), hlev]
      simp [β, ha.right, hζ.right])).map (f := id) (A' := A ∩ offOthers L (comp i) ∩ W)
      (B' := range (L.toCircle (comp i))) continuousOn_id
      (fun q hq => ⟨⟨hq.1, mem_offOthers_iff.2 fun hqL => hsub (harc q hqL hq.1 hq.2)⟩,
        hVW i (hψV hq.2)⟩)
      fun q hq hqa hqK => hqa (harc q (range_toCircle_subset_carrier _ hqK) hq.1 hq.2)
  obtain ⟨O, hO, hO'⟩ := hζ.isDisc i
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((2 * s - 1 : ℝ) : ℂ) ∈ axisSeg := fun s hs =>
    mem_image_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine BP.IsAvoidingHomotopic.hasShadow (σ := fun s => ζ i ((2 * s - 1 : ℝ) : ℂ))
    (hsh.congr (fun s hs => ?_) fun s _ => L.toCircle_exp _ _)
    (hO.contMDiffOn.continuousOn.comp (by fun_prop) fun s hs => hO' (hseg s hs))
    fun s hs hm => disjoint_left.1 (hζ.avoids i) (mem_image_of_mem _ (hseg s hs)) hm
  show e (ζ i _) = v (σ i _, 0)
  rw [hσζ i _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hlev]

/-- The planes through the axes. -/
theorem exists_axisPlanes {x y : Fin k → P.D.Surface} {A : Set P.D.Surface}
    {ζ : Fin k → ℂ → P.D.Surface} (hζ : IsAxes x y A ζ) :
    ∃ σ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier,
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (σ i)) ∧
      (∀ i, Injective (σ i)) ∧ ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, σ i !₂[s, 0] = d (ζ i s) := by
  choose O hO hsub using hζ.isDisc
  choose σ h1 h2 h3 using fun i => exists_axisPlane d (hO i) (hsub i)
  exact ⟨σ, h1, h2, h3⟩

/-- **The squeeze.**  A placed link with axes, every component of which crosses the surface, is
isotopic to a placed one inside a given open set about the axes, with homotopies to shadows
inside it. -/
theorem IsPlacedFor.exists_squeezed (h : P.IsPlacedFor L comp U e) (hcomp : Surjective comp)
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    {W : Set M.carrier} (hW : IsOpen W) (hWax : e '' (axisSet ξ ∪ axisSet η) ⊆ W) :
    ∃ L', L.IsotopicB L' ∧ P.IsPlacedFor L' comp U e ∧ L'.carrier ⊆ W ∧
      P.IsShadowedWithin L' comp U e W := by
  obtain ⟨T, d, u, hu, hu', hlev⟩ := h.exists_bicollars
  obtain ⟨σ, hσ, hσi, hσξ⟩ := exists_axisPlanes (d := d) hξ
  obtain ⟨τ, hτ, hτi, hτη⟩ := exists_axisPlanes (d := d) hη
  obtain ⟨V, hV, hξV, hVW, hVd⟩ := exists_axisNeighbourhoods h.isEmbedding hξ hW
    ((image_mono subset_union_left).trans hWax)
  obtain ⟨V', hV', hηV, hV'W, hV'd⟩ := exists_axisNeighbourhoods h.isEmbedding hη hW
    ((image_mono subset_union_right).trans hWax)
  obtain ⟨L₁, θ, θ', φ, φ', hiso, hpl, -, hθ, hφ, hc, hc'⟩ := h.exists_chartedLink hξ hη hu hu'
    hlev hσ hσi hσξ hτ hτi hτη hV hV' hξV hηV
  have hin : ∀ {v : T.carrier × ℝ → M.carrier} {A : Set M.carrier}
      {ρ : EuclideanSpace ℝ (Fin 2) → T.carrier}
      {X a : Set M.carrier}, HasChartWithin v A ρ X a → a ⊆ X := fun ⟨_, _, hψ, hr⟩ =>
    hψ.image_eq ▸ (image_subset_range _ _).trans hr
  refine ⟨L₁, hiso, hpl, (hpl.carrier_subset_arcs hcomp hθ hφ).trans (union_subset
    (iUnion_subset fun i => (hin (hc i)).trans (hVW i))
    (iUnion_subset fun i => (hin (hc' i)).trans (hV'W i))), fun i => ?_, fun i => ?_⟩
  · exact ⟨θ i, θ' i, hθ.lt i, by rw [Knot.Link.toCircle_exp, hθ.left],
      by rw [Knot.Link.toCircle_exp, hθ.right],
      fun s hs => by
        rw [Knot.Link.toCircle_exp]
        by_contra hU
        exact disjoint_left.1 h.disjoint_sides.1 hU (hθ.mem i s hs),
      hasShadow_of_chart hξ hθ hlev hσξ hc hVd hVW
        (fun q hq => (hpl.mem_arcSet_of_mem hcomp hθ hφ hq).1) i⟩
  · exact ⟨φ i, φ' i, hφ.lt i,
      ⟨P.z (π i), mem_range_self _, by rw [Knot.Link.toCircle_exp, hφ.right]; rfl⟩,
      by rw [Knot.Link.toCircle_exp, hφ.left],
      fun s hs hcl => by
        rw [Knot.Link.toCircle_exp] at hcl
        exact disjoint_left.1 h.disjoint_sides.2 hcl (hφ.mem i s hs),
      hasShadow_of_chart hη hφ (fun p => by simpa using hlev p) hτη hc' hV'd hV'W
        (fun q hq => (hpl.mem_arcSet_of_mem hcomp hθ hφ hq).2) i⟩

/-- The arcs of one side carried onto those of another link with charts in the same disjoint open
sets. -/
private theorem exists_carried {A : Set M.carrier} {v : T.carrier × ℝ → M.carrier}
    {x y : Fin k → P.D.Surface} (hS : P.IsSideSetting U e A v d x y)
    (hL : P.IsPlacedFor L comp U e) (hst : IsStraightened L e v d) {θ θ' : Fin k → ℝ}
    {σ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier} {V : Fin k → Set M.carrier}
    (hVd : Pairwise fun i j => Disjoint (V i) (V j))
    (hc : ∀ i, HasChartWithin v A (σ i) (V i) (arcSet L comp θ θ' i)) (a : Fin k → Set M.carrier)
    (hca : ∀ i, HasChartWithin v A (σ i) (V i) (a i)) :
    ∃ L', P.IsMovedWithin comp U e A v d L L' ∧ ∀ i, arcSet L' comp θ θ' i = a i := by
  refine hS.exists_arcMoves hL hst (fun i b => b = a i) fun L' _ hj i hi => ?_
  obtain ⟨ε, ψ, hψ, hψV⟩ := hc i
  obtain ⟨ε', ψ', hψ', hψ'V⟩ := hca i
  obtain ⟨Φ, C, hΦ, h0, hC, hCA, hCr, hfix, himg⟩ := hψ.exists_isotopy hψ'
  refine ⟨Φ, C, hΦ, h0, hC, hCA, hfix, fun j hji => ?_, hi.symm ▸ himg⟩
  obtain ⟨ε₂, ψ₂, hψ₂, hψ₂V⟩ : HasChartWithin v A (σ j) (V j) (arcSet L' comp θ θ' j) := by
    rcases hj j with hj | hj
    exacts [hj ▸ hc j, hj ▸ hca j]
  exact (hVd hji.symm).mono (hCr.trans (union_subset hψV hψ'V))
    (hψ₂.image_eq ▸ (image_subset_range _ _).trans hψ₂V)

/-- **Uniqueness.**  Two links placed for one diagram with axes, every component of which crosses
the surface, are isotopic. -/
theorem IsPlacedFor.isotopicB {L' : Knot.Link (𝓡 3) M.carrier r}
    (h : P.IsPlacedFor L comp U e) (h' : P.IsPlacedFor L' comp U e) (hcomp : Surjective comp)
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) : L.IsotopicB L' := by
  obtain ⟨T, d, u, hu, hu', hlev⟩ := h.exists_bicollars
  obtain ⟨σ, hσ, hσi, hσξ⟩ := exists_axisPlanes (d := d) hξ
  obtain ⟨τ, hτ, hτi, hτη⟩ := exists_axisPlanes (d := d) hη
  obtain ⟨V, hV, hξV, -, hVd⟩ := exists_axisNeighbourhoods h.isEmbedding hξ isOpen_univ
    (subset_univ _)
  obtain ⟨V', hV', hηV, -, hV'd⟩ := exists_axisNeighbourhoods h.isEmbedding hη isOpen_univ
    (subset_univ _)
  obtain ⟨L₁, θ, θ', φ, φ', hiso, hpl, hst, hθ, hφ, hc, hc'⟩ := h.exists_chartedLink hξ hη hu hu'
    hlev hσ hσi hσξ hτ hτi hτη hV hV' hξV hηV
  obtain ⟨K, α, α', β, β', hisoK, hplK, -, hα, hβ, hcK, hcK'⟩ := h'.exists_chartedLink hξ hη hu hu'
    hlev hσ hσi hσξ hτ hτi hτη hV hV' hξV hηV
  obtain ⟨hd₁, hd₂⟩ := h.disjoint_sides
  have hS := h.isSideSetting_lower hu hlev
  have hS' := h.isSideSetting_upper (π := π) hu' hlev
  obtain ⟨L₂, hm₂, he₂⟩ := exists_carried hS hpl hst hVd hc (arcSet K comp α α') hcK
  have hφ₂ := hm₂.isArcSide_other hφ hd₁ fun p => (h.mem_sides p).2
  obtain ⟨L₃, hm₃, he₃⟩ := exists_carried hS' hm₂.placed (isStraightened_reverse hm₂.straight)
    hV'd (fun i => (hm₂.arcSet_eq hd₁ (hφ.arcSet_subset (fun p => (h.mem_sides p).2) i)).symm ▸
      hc' i) (arcSet K comp β β') hcK'
  have hθ₂ := hS.isArcSide hθ hm₂
  have hθ₃ := hm₃.isArcSide_other hθ₂ hd₂ fun p => (h.mem_sides p).1
  have hφ₃ := hS'.isArcSide hφ₂ hm₃
  have he : ∀ i, arcSet L₃ comp θ θ' i = arcSet K comp α α' i := fun i =>
    (hm₃.arcSet_eq hd₂ (hθ₂.arcSet_subset (fun p => (h.mem_sides p).1) i)).trans (he₂ i)
  refine hiso.trans (hm₂.isotopic.trans (hm₃.isotopic.trans ?_)) |>.trans hisoK.symm
  have hkey : ∀ {α₁ α₂ γ₁ γ₂ : Fin k → ℝ} (c : Fin r) (t : ℝ) (i : Fin k),
      arcSet L₃ comp α₁ α₂ i = arcSet K comp γ₁ γ₂ i → K c t ∈ arcSet K comp γ₁ γ₂ i →
      K c t ∈ range (L₃ c) := by
    intro α₁ α₂ γ₁ γ₂ c t i hi hm
    obtain ⟨s, -, hs⟩ := hi.ge hm
    obtain ⟨s', -, hs'⟩ := hm
    obtain rfl : comp i = c := (K.injective hs').1
    exact ⟨s, hs⟩
  refine isotopicB_of_range_subset L₃ K (fun c => ?_) fun c f hf hanti hK => ?_
  · rintro _ ⟨t, rfl⟩
    rcases hplK.carrier_subset_arcs hcomp hα hβ (mem_iUnion.2 ⟨c, t, rfl⟩) with hm | hm <;>
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exacts [hkey c t i (he i) hi, hkey c t i (he₃ i) hi]
  · obtain ⟨i, rfl⟩ := hcomp c
    obtain ⟨a, ha, hevK⟩ := hplK.crossesIn i
    obtain ⟨b, hb, hev⟩ := hm₃.placed.crossesIn i
    rw [Knot.Link.toCircle_exp] at ha hb
    obtain ⟨-, n, hn⟩ := L₃.injective ((hK a).symm.trans (ha.trans hb.symm))
    have htend : Tendsto (fun v => f a - f (a + v)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact ((continuous_const (y := f a)).sub (hf.comp (continuous_const.add continuous_id))
          ).tendsto' 0 0 (by simp)
      · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
        exact sub_pos.2 (hanti (show a < a + v by linarith))
    obtain ⟨v, hv, hv'⟩ := (hevK.and (htend.eventually hev)).exists
    refine hv'.2 (subset_closure ?_)
    have := hv.1
    rw [Knot.Link.toCircle_exp, hK] at this
    rw [Knot.Link.toCircle_exp, show b - (f a - f (a + v)) = f (a + v) - n * (2 * Real.pi) by
      linarith, (L₃.periodic _).sub_int_mul_eq n]
    exact this

end LinkPointed

end FloerAnalysis.Link

end
