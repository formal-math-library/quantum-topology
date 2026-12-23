/-
Exchanging neighbouring holes of the model is a braiding move.
-/
import Canon.BordismPresentation.GenusZero.Proofs.PairNode
import Canon.Lemmas.BordismPresentation.GenusZero.ParamIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.BordismPresentation.GenusZero.AxialIsotopy

/-!
# Braidings change the parametrisation by half twists

In a bracketing with a node of the holes `i` and `i + 1`, the braiding move in that node carries
the marking of a parametrisation composed with the half twist at the node to that of the
parametrisation.  This half twist differs from `adjacentTwist` by an isotopy of the model.

## Main results

* `BordismPresentation.GenusZero.IsTreeMarking.isBraidingMove`: the move.
* `BordismPresentation.GenusZero.modelIsotopic_nodeTwist`: the isotopy.
* `BordismPresentation.GenusZero.exists_treeConnected_adjacentTwist`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k i : ℕ}

/-- A homeomorphism of the model conjugates an isotopy to the identity fixed off the open model
to another one. -/
theorem isotopicThrough_conj_modelHomeo {a σ : ℂ ≃ₜ ℂ} (hσ : IsModelHomeo k σ)
    (ha : Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion k)ᶜ) a 1) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion k)ᶜ) (σ⁻¹ * a * σ) 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 ha
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => σ.symm (F (p.1, σ p.2)), ?_⟩, fun z => ?_,
    fun z => ?_, fun t => ?_⟩
  · exact σ.symm.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (σ.continuous.comp continuous_snd)))
  · exact congrArg σ.symm (h0 (σ z))
  · show σ.symm (F (1, σ z)) = z
    rw [h1, Homeomorph.one_apply, σ.symm_apply_apply]
  · obtain ⟨l, hl, hlF⟩ := hF t
    refine ⟨σ⁻¹ * l * σ, fun z hz => ?_, fun z => congrArg σ.symm (hlF (σ z))⟩
    show σ.symm (l (σ z)) = z
    rw [hl (σ z) fun h => hz ((hσ.mem_modelRegion_iff z).1 h), σ.symm_apply_apply]

/-- The half twist at a node of two neighbouring holes is isotopic to `adjacentTwist`. -/
theorem modelIsotopic_nodeTwist (hi : i + 1 < k) {t : Bracketing Unit} (ht : size t = k)
    (hx : (i, 1, 1) ∈ pieces 0 t) :
    ModelIsotopic k (nodeTwist k i) (adjacentTwist k i) := by
  set μ := nodeMap k i 1 1 with hμ
  set τ := radialMap.trans (Homeomorph.addLeft (nodeCentre k i 2)) with hτ
  have hμτ : ∀ u, u ∉ Planar.openHoledDisc 2 Planar.pantsHoles → τ u = μ u := by
    intro u hu
    have hN := isNodeMap_base (p := 1) (q := 1) le_rfl le_rfl
    show nodeCentre k i 2 + radialMap u = nodeCentre k i (1 + 1) + baseNodeMap 1 1 u
    rw [Planar.mem_openHoledDisc_pants] at hu
    simp only [not_and_or, not_lt] at hu
    rcases hu with h | h | h
    · rw [isNodeMap_radialMap.outer u h, hN.outer u h]
    · rw [isNodeMap_radialMap.left u h, hN.left u h]
    · rw [isNodeMap_radialMap.right u h, hN.right u h]
  -- the two node maps differ by an axial homeomorphism of the node
  set a : ℂ ≃ₜ ℂ := τ.symm.trans μ with ha
  have hτconj : ∀ u, τ (conj u) = conj (τ u) := fun u => by
    show nodeCentre k i 2 + radialMap (conj u) = conj (nodeCentre k i 2 + radialMap u)
    rw [isNodeMap_radialMap.map_conj, map_add, nodeCentre, Complex.conj_ofReal]
  have hτim : ∀ u : ℂ, (τ u).im = (radialMap u).im := fun u => by
    show (nodeCentre k i 2 + radialMap u).im = _
    rw [Complex.add_im, nodeCentre, Complex.ofReal_im, zero_add]
  have hnode : ∀ z : ℂ, z ∈ nodeRegion k (i, 1, 1) ↔ ‖z - nodeCentre k i 2‖ < nodeRadius 2 ∧
      1 / 2 < ‖z - nodeCentre k i 1‖ ∧ 1 / 2 < ‖z - nodeCentre k (i + 1) 1‖ := fun z => by
    simp only [nodeRegion, Set.mem_sdiff, mem_union, mem_ball, mem_closedBall, dist_eq_norm,
      nodeRadius_one, not_or, not_le]
  have haiso : ModelIsotopic k a 1 := by
    refine modelIsotopic_one_of_axial (a := 2 * (i : ℝ) + ((2 : ℕ) : ℝ) - k) (R := nodeRadius 2)
      (c := fun b : Bool => bif b then 2 * ((i + 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - k
        else 2 * (i : ℝ) + ((1 : ℕ) : ℝ) - k) (ρ := fun _ => 1 / 2) (fun b => ?_)
      (fun z hz hz' => nodeRegion_subset_modelRegion ht hx
        ((hnode z).2 ⟨hz, hz' false, hz' true⟩)) (fun z => ?_) (fun z hz => ?_) (fun z hz' => ?_)
    · rw [nodeRadius_two]
      cases b <;> simp only [cond_false, cond_true, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        <;> ring_nf <;> norm_num
    · obtain ⟨u, rfl⟩ := τ.surjective z
      show μ (τ.symm (conj (τ u))) = conj (μ (τ.symm (τ u)))
      rw [← hτconj, τ.symm_apply_apply, τ.symm_apply_apply, hμ, nodeMap_apply, nodeMap_apply,
        (isNodeMap_base le_rfl le_rfl).map_conj, map_add, nodeCentre, Complex.conj_ofReal]
    · obtain ⟨u, rfl⟩ := τ.surjective z
      show 0 < (μ (τ.symm (τ u))).im
      rw [τ.symm_apply_apply, hμ, nodeMap_apply, Complex.add_im, nodeCentre, Complex.ofReal_im,
        zero_add]
      rw [hτim] at hz
      refine (isNodeMap_base le_rfl le_rfl).im_pos u ?_
      rw [radialMap_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at hz
      exact pos_of_mul_pos_right hz (mul_pos (by norm_num)
        (FusionWitness.stretchFactor_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          _)).le
    · have hz : z ∉ nodeRegion k (i, 1, 1) := fun h => by
        obtain ⟨h0, h1, h2⟩ := (hnode z).1 h
        rcases hz' with h' | ⟨b, h'⟩
        · exact absurd h0 (not_lt.2 h')
        · cases b
          · exact absurd h1 (not_lt.2 h')
          · exact absurd h2 (not_lt.2 h')
      obtain ⟨u, rfl⟩ := μ.surjective z
      have h := hμτ u fun h => hz ((nodeMap_mem_nodeRegion le_rfl le_rfl).2 h)
      show μ (τ.symm (μ u)) = μ u
      conv_lhs => rw [← h, τ.symm_apply_apply]
  -- conjugation by it turns `adjacentTwist` into the half twist at the node
  have hconj : nodeTwist k i = a * adjacentTwist k i * a⁻¹ := by
    ext z
    obtain ⟨u, rfl⟩ := μ.surjective z
    show nodeTwist k i (μ u) = μ (τ.symm (adjacentTwist k i (τ (μ.symm (μ u)))))
    rw [μ.symm_apply_apply, hμ, nodeTwist_nodeMap]
    refine congrArg _ (τ.injective ?_)
    rw [τ.apply_symm_apply]
    exact (adjacentTwist_eq u).symm
  have ha1 : Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion k)ᶜ) a 1 := by
    simpa [ModelIsotopic] using haiso
  rw [ModelIsotopic, hconj, ← mul_assoc, ← mul_assoc]
  exact (isotopicThrough_conj_modelHomeo (isModelHomeo_adjacentTwist hi) ha1).mul_one
    ha1.inv_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ : ℂ → S} {t : Bracketing Unit}

omit [FiniteDimensional ℝ E] in
/-- The braiding move in a node of two neighbouring holes carries the marking of a parametrisation
composed with the counterclockwise half twist at the node back to that of the parametrisation. -/
theorem IsTreeMarking.isBraidingMove {M M' : Marking X} (hM : IsTreeMarking X Φ t M)
    (hM' : IsTreeMarking X (Φ ∘ nodeTwist k i) t M') (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    (ht : size t = k) (hx : (i, 1, 1) ∈ pieces 0 t) : M'.IsBraidingMove M := by
  set μ := nodeMap k i 1 1 with hμ
  have hcurves : treeCircles t = nodeCircle k '' {x | x ∈ (pieces 0 t).tail} := by rw [← ht]; rfl
  have hpoints : treePoints t = nodePoint k '' {x | x ∈ (pieces 0 t).tail} := by rw [← ht]; rfl
  have hseams : treeSeams t = ⋃ x ∈ {x | x ∈ pieces 0 t}, nodeSeams k x := by rw [← ht]; rfl
  have hφ : M.IsStandardChart (Φ ∘ μ) := hM.isStandardChart_nodeMap (x := (i, 1, 1)) hΦ ht hk hx
  have hball : ∀ z, z ∉ ball (nodeCentre k i 2) (nodeRadius 2) → nodeTwist k i z = z :=
    fun z hz => nodeTwist_of_le (by rwa [mem_ball, dist_eq_norm, not_lt] at hz)
  have hcirc : ∀ y ∈ (pieces 0 t).tail, ∀ z ∈ nodeCircle k y, nodeTwist k i z = z := by
    intro y hy z hz
    refine hball z fun h => ?_
    rcases eq_or_ne y (i, 1, 1) with rfl | hne
    · exact (mem_ball.1 h).ne hz
    · exact disjoint_left.1 (disjoint_pair_of_mem_pieces hx (List.mem_of_mem_tail hy) hne).2 hz h
  have hseam : ∀ y ∈ pieces 0 t, y ≠ (i, 1, 1) → ∀ A ∈ nodeSeams k y, ∀ z ∈ A,
      z ∉ ball (nodeCentre k i 2) (nodeRadius 2) := fun y hy hne A hA z hz =>
    disjoint_left.1 (disjoint_pair_of_mem_pieces hx hy hne).1
      (nodeSeam_subset (mem_pieces hy).1 (mem_pieces hy).2.1 hA hz)
  have hfixA : ∀ y ∈ pieces 0 t, y ≠ (i, 1, 1) → ∀ A ∈ nodeSeams k y,
      (Φ ∘ nodeTwist k i) '' A = Φ '' A := fun y hy hne A hA => by
    refine image_congr fun z hz => ?_
    rw [Function.comp_apply, hball z (hseam y hy hne A hA z hz)]
  have hpair : ∀ s, (Φ ∘ nodeTwist k i) '' (μ '' s) = (Φ ∘ μ) '' (Planar.halfTwist '' s) := by
    intro s
    rw [image_image, image_image]
    exact image_congr fun z _ => congrArg Φ (nodeTwist_nodeMap z)
  refine ⟨Φ ∘ μ, hφ, ?_, ?_, ?_⟩
  · rw [hM'.curves_eq, hM.curves_eq]
    refine image_congr fun C hC => ?_
    rw [hcurves] at hC
    obtain ⟨y, hy, rfl⟩ := hC
    refine image_congr fun z hz => ?_
    rw [Function.comp_apply, hcirc y hy z hz]
  · rw [hM'.points_eq, hM.points_eq]
    refine image_congr fun z hz => ?_
    rw [hpoints] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨hp, -, -, -⟩ := mem_pieces (List.mem_of_mem_tail hy)
    rw [Function.comp_apply, hcirc y hy _ (nodePoint_mem_nodeCircle (by omega))]
  ext B
  rw [hM'.seams_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨y, hy, hA'⟩ := mem_iUnion₂.1 (hseams ▸ hA)
    rcases eq_or_ne y (i, 1, 1) with rfl | hne
    · obtain ⟨s, hs, rfl⟩ := hA'
      exact Or.inr ⟨s, hs, (hpair s).symm⟩
    refine Or.inl ?_
    show (Φ ∘ nodeTwist k i) '' A ∈ _
    rw [hfixA y hy hne A hA']
    refine ⟨hM.seams_eq ▸ mem_image_of_mem _ hA, ?_⟩
    rintro ⟨-, p, ⟨z, hz, rfl⟩, w, hw, hwp⟩
    have hw' : μ w ∈ nodeRegion k (i, 1, 1) := (nodeMap_mem_nodeRegion le_rfl le_rfl).2 hw
    have hzw : z = μ w := hΦ.injOn (ht ▸ treeSeam_subset hA hz)
      (modelRegion_subset_modelDisc (nodeRegion_subset_modelRegion ht hx hw')) hwp.symm
    have hb : μ w ∈ ball (nodeCentre k i (1 + 1)) (nodeRadius (1 + 1)) :=
      nodeRegion_subset_ball (x := (i, 1, 1)) hw'
    exact hseam y hy hne A hA' z hz (by rw [hzw]; exact hb)
  · rintro (⟨hB, hnot⟩ | ⟨s, hs, rfl⟩)
    · rw [hM.seams_eq] at hB
      obtain ⟨A, hA, rfl⟩ := hB
      obtain ⟨y, hy, hA'⟩ := mem_iUnion₂.1 (hseams ▸ hA)
      rcases eq_or_ne y (i, 1, 1) with rfl | hne
      · obtain ⟨s, hs, rfl⟩ := hA'
        refine absurd ?_ hnot
        rw [hφ.2]
        exact ⟨s, hs, image_comp _ _ _⟩
      · exact ⟨A, hA, hfixA y hy hne A hA'⟩
    · exact ⟨μ '' s, hseams ▸ mem_iUnion₂.2 ⟨_, hx, mem_image_of_mem _ hs⟩, hpair s⟩

/-- The component of the graph of moves is unchanged when a parametrisation is composed with the
half twist of neighbouring holes. -/
theorem exists_treeConnected_adjacentTwist (hΦ : IsParam X k Φ) (hi : i + 1 < k) :
    ∃ t, size t = k ∧ TreeConnected X Φ t (Φ ∘ adjacentTwist k i) t := by
  obtain ⟨t, ht, hx⟩ := exists_pair_mem_pieces hi
  refine ⟨t, ht, fun M M' hM hM' hT hT' => ?_⟩
  have hk : 2 ≤ k := by omega
  have hg := isModelHomeo_nodeTwist (k := k) hi
  obtain ⟨M₁, hT₁, hM₁⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo hg) ht hk
  have hcls : stdVertex M₁ hM₁ = stdVertex M' hM' := Subtype.ext
    (toClass_eq_of_modelIsotopic hΦ (isModelHomeo_adjacentTwist hi)
      (modelIsotopic_nodeTwist hi ht hx) ht hT₁ hT')
  rw [← hcls]
  by_cases e : stdVertex M hM = stdVertex M₁ hM₁
  · rw [e]
  exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inr
    ⟨M₁, M, rfl, rfl, Or.inr (Or.inl (hT.isBraidingMove hT₁ hΦ hk ht hx))⟩⟩)

end BordismPresentation.GenusZero
