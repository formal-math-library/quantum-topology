/-
Surgery along the last of several Y-graphs moved into a copy of the standard pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.CapEmbedding
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeTurn
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.WindowSurgery

/-!
# A Y-graph at the bottom of a stacked cobordism

Y-graphs in disjoint neighbourhoods are engulfed by placed handlebodies of genus three with
connected complement; the last of them is pulled to the bottom of the cobordism stacked on a
product layer, where it becomes the standard Y-graph of the cap of genus three in a copy of the sum
of the layer with the cap, the other Y-graphs staying outside.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_modelEmbedding`: the copy.
* `FiniteTypeFoundations.Cobordism.exists_pairEmbedding`: the copy, for Y-graphs.
-/

open Set Topology TopManifold Clasper Real
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

open FiniteTypeFoundations.LocalDegree

/-- The standard solid tori fill a compact part of the region of the handlebody. -/
theorem isCompact_iUnion_standardTube :
    IsCompact (⋃ c, standardTube c '' ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1)) := by
  have h := isFramedTubes_standardTube
  refine isCompact_iUnion fun c => ?_
  have e : standardTube c '' ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1) =
      standardTube c '' (Icc 0 (2 * π) ×ˢ Metric.closedBall (0 : ℂ) 1) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hmem := toIcoMod_mem_Ico two_pi_pos 0 t
    rw [zero_add] at hmem
    refine ⟨(toIcoMod two_pi_pos 0 t, w), ⟨⟨hmem.1, hmem.2.le⟩, hw⟩, ?_⟩
    refine (h.apply_eq_iff (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hw)).2
      ⟨rfl, rfl, Clasper.exp_mul_I_eq_of_sub_eq (k := -toIcoDiv two_pi_pos 0 t) ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((h.2.1 c).continuousOn.mono (prod_mono_left (subset_univ _)))

/-- A solid torus of the flat Y-clasper lies in the region of the handlebody. -/
theorem coe_standardTube (c : Bool × Fin 3) (q : ℝ × ℂ) :
    Subtype.val (p := (· ∈ handlebodyRegion)) (standardTube c q) = toSpace (flatYTube c q) := by
  obtain ⟨S, -, -, -, hSm, hSf⟩ := exists_handlebodySqueeze
  refine coe_opensLift (toSpace_mem_handlebodyRegion ?_)
  have e : S (flatYTube c q) = flatYTube c q := hSf (flatYTube_mem_flatYTubeRegion c q)
  exact e ▸ hSm (flatYDomain_subset_flatYPunctured (flatYTube_mem_flatYDomain c q))

/-- **One of several placed handlebodies stands in a copy of the sum of a layer and the cap**, at
the bottom of the cobordism stacked on the layer: a given compact part of the inside of the cap
keeps its place, and the other handlebodies stay outside. -/
theorem exists_modelEmbedding {g f : ℕ} (M : Cobordism g f) {κ : Type} [Finite κ] (l : κ)
    {E : κ → Space → M.carrier} (hE : ∀ a, IsOpenEmbedding (modelOpen.domRestrict (E a)))
    (hEc : ∀ a, ∀ x ∈ modelOpen, Carries spaceClass (localClass M.orientation) (E a) x)
    (hEi : ∀ a, E a '' modelOpen ⊆ manifoldInterior 3 M.carrier)
    (hEd : Pairwise fun a b => Disjoint (E a '' modelOpen) (E b '' modelOpen))
    {X : Cobordism g f} {i : C(M.carrier, X.carrier)}
    {j : C((Cobordism.identity f).carrier, X.carrier)}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = (Cobordism.identity f).top x)
    (ht : ∀ x, X.top x = i (M.top x)) (hbo : ∀ x, X.bottom x = j ((Cobordism.identity f).bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M.side q))
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 →
        X.side p = j ((Cobordism.identity f).side q))
    {N : Cobordism (f + 3) (f + 0)} {iN : C((Cobordism.identity f).carrier, N.carrier)}
    {jN : C(capCobordism.carrier, N.carrier)}
    (hiN : IsEmbedding iN) (hjN : IsEmbedding jN) (hcovN : range iN ∪ range jN = univ)
    (hmN : ∀ a b, iN a = jN b ↔ ∃ y z, a = (Cobordism.identity f).side (rightFace y z) ∧
      b = capCobordism.side (leftFace y z))
    (hb₁ : ∀ x, N.bottom (sumLeft f 0 x) = iN ((Cobordism.identity f).bottom x))
    (hb₂ : ∀ x, N.bottom (sumRight f 0 x) = jN (capCobordism.bottom x))
    (hs₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord f f 3 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = iN ((Cobordism.identity f).side q))
    (hs₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord f f 3 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = jN (capCobordism.side q))
    {K : Set Space} (hK : IsCompact K) (hKi : K ⊆ interior (standardHandlebody 3)) :
    ∃ J : C(N.carrier, X.carrier),
      IsEmbedding J ∧ (∀ x, J (N.bottom x) = X.bottom x) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = J (N.side q)) ∧
      (∀ a, J a ∈ range X.param → a ∈ range N.bottom ∪ range N.side) ∧
      (∀ c, (capHomeomorph c : Space) ∈ K → J (jN c) = i (E l (capPlace (capHomeomorph c)))) ∧
      ∀ a, a ≠ l → Disjoint (i '' (E a '' modelCore)) (range J) := by
  classical
  have hM := M.isTopologicalManifold
  have hX := X.isTopologicalManifold
  have := hX.t2Space
  have := hM.t2Space
  have := M.compactSpace
  have hoff := interior_sdiff_range_lower hi hcov hm ht hu
  obtain ⟨hie, hio⟩ := preservesOn_upper hi hcov hm ht
  -- the placed handlebodies in the stacked cobordism
  set F : κ → Space → X.carrier := fun a => i ∘ E a with hF
  set A : Set X.carrier := i '' ⋃ a, E a '' modelCore with hA
  have hAc : IsCompact A := (isCompact_iUnion fun a => isCompact_modelCore.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 (hE a).continuous).mono
      modelCore_subset_modelOpen)).image i.continuous
  have hAi : A ⊆ i '' manifoldInterior 3 M.carrier := image_mono (iUnion_subset fun a =>
    (image_mono modelCore_subset_modelOpen).trans (hEi a))
  have hconn : IsPreconnected (manifoldInterior 3 X.carrier \ (range j ∪ A)) := by
    rw [← sdiff_sdiff, hoff, hA, ← image_sdiff hi.injective]
    refine IsPreconnected.image ?_ _ i.continuous.continuousOn
    haveI := Fintype.ofFinite κ
    simpa using M.isPreconnected_interior_diff Finset.univ hE hEi hEd
  have hFe : ∀ a, IsOpenEmbedding (modelOpen.domRestrict (F a)) := fun a => by
    let ρ : modelOpen → manifoldInterior 3 M.carrier := fun x => ⟨E a x, hEi a ⟨x, x.2, rfl⟩⟩
    have hρ : IsOpenEmbedding ρ := IsOpenEmbedding.of_comp ρ
      (LocalDegree.isOpen_manifoldInterior hM).isOpenEmbedding_subtypeVal (hE a)
    exact hie.comp hρ
  have hFc : ∀ a, ∀ x ∈ modelOpen, Carries spaceClass (localClass X.orientation) (F a) x :=
    fun a x hx => (hEc a x hx).comp ((preservesOn_iff hM hX (LocalDegree.isOpen_manifoldInterior hM)
      hie).1 hio _ (hEi a ⟨x, hx, rfl⟩) (hEi a ⟨x, hx, rfl⟩))
  obtain ⟨η, ψ, C, hη, hη1, hψ, hψi, hψc, hC, hψC, hCF, hψF, hψe⟩ :=
    exists_bottomChart (hFe l) (hFc l)
  have hCj : Disjoint C (range j) := disjoint_left.2 fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hCF hx
    exact (hoff.symm.subset ⟨E l v, hEi l ⟨v, hv, rfl⟩, rfl⟩).2
  have hψA : ∀ u, ψ u ∈ A ↔ 0 ≤ u 2 := fun u => by
    rw [← hψF u]
    constructor
    · intro h
      obtain ⟨v, hv, hev⟩ := hCF (hψC ⟨u, rfl⟩)
      rw [← hev] at h ⊢
      obtain ⟨y, hy, e⟩ := h
      obtain ⟨a, w, hw, rfl⟩ := mem_iUnion.1 hy
      have ha : a = l := by_contra fun hne => disjoint_left.1 (hEd hne)
        ⟨w, modelCore_subset_modelOpen hw, rfl⟩ ⟨v, hv, (hi.injective e).symm⟩
      subst ha
      exact ⟨w, hw, e⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨E l v, mem_iUnion.2 ⟨l, v, hv, rfl⟩, e⟩
  set e : Space → X.carrier := F l ∘ capPlace with he
  have hmaps : MapsTo capPlace (standardHandlebody 3) modelOpen := fun v hv =>
    modelCore_subset_modelOpen ⟨v, hv, rfl⟩
  have hFon : ContinuousOn (F l) modelOpen :=
    continuousOn_iff_continuous_domRestrict.2 (hFe l).continuous
  obtain ⟨J, hJ, hJb, hJs, hJp, hJK, hJA⟩ := exists_capEmbedding hi hj hcov hm ht hbo hu hdn
    (isBoxBody_standardHandlebody 3) capHomeomorph (fun q => capHomeomorph_param _)
    (fun x => capHomeomorph_param _) hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂
    (hFon.comp continuousOn_capPlace hmaps)
    ((injOn_iff_injective.2 (hFe l).injective).comp injOn_capPlace hmaps) hAc.isClosed hAi
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨l, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩)
    hconn hη hη1 hψ hψi hψc hC hψC hCj hψA hψe hK hKi
  refine ⟨J, hJ, hJb, hJs, hJp, fun c hc => ?_, fun a ha => disjoint_left.2 ?_⟩
  · have h := hJK (capHomeomorph c) hc
    rwa [capHomeomorph.symm_apply_apply] at h
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨n, hn⟩
    obtain ⟨u, hu', hue⟩ := hJA n (hn ▸ ⟨_, mem_iUnion.2 ⟨a, v, hv, rfl⟩, rfl⟩)
    exact disjoint_left.1 (hEd ha) ⟨v, modelCore_subset_modelOpen hv, rfl⟩
      ⟨capPlace u, hmaps hu', hi.injective (hue.trans hn)⟩

/-- **The last Y-graph stands in a copy of the sum of a layer and the cap**, at the bottom of the
cobordism stacked on the layer. -/
theorem exists_pairEmbedding {g f k : ℕ} (M : Cobordism g f) (P : M.InteriorPiece)
    {G : Fin (k + 1) → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin (k + 1) → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {X : Cobordism g f} {i : C(M.carrier, X.carrier)}
    {j : C((Cobordism.identity f).carrier, X.carrier)}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = (Cobordism.identity f).top x)
    (ht : ∀ x, X.top x = i (M.top x)) (hbo : ∀ x, X.bottom x = j ((Cobordism.identity f).bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M.side q))
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 →
        X.side p = j ((Cobordism.identity f).side q))
    {N : Cobordism (f + 3) (f + 0)} {iN : C((Cobordism.identity f).carrier, N.carrier)}
    {jN : C(capCobordism.carrier, N.carrier)}
    (hiN : IsEmbedding iN) (hjN : IsEmbedding jN) (hcovN : range iN ∪ range jN = univ)
    (hmN : ∀ a b, iN a = jN b ↔ ∃ y z, a = (Cobordism.identity f).side (rightFace y z) ∧
      b = capCobordism.side (leftFace y z))
    (hb₁ : ∀ x, N.bottom (sumLeft f 0 x) = iN ((Cobordism.identity f).bottom x))
    (hb₂ : ∀ x, N.bottom (sumRight f 0 x) = jN (capCobordism.bottom x))
    (hs₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord f f 3 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = iN ((Cobordism.identity f).side q))
    (hs₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord f f 3 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = jN (capCobordism.side q)) :
    ∃ (J : C(N.carrier, X.carrier)) (K : Set N.carrier)
      (U' : Fin (k + 1) → Set P.space.carrier)
      (κ' : Fin (k + 1) × (Bool × Fin 3) → ℝ × ℂ → P.space.carrier),
      IsEmbedding J ∧ (∀ x, J (N.bottom x) = X.bottom x) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = J (N.side q)) ∧
      (∀ a, J a ∈ range X.param → a ∈ range N.bottom ∪ range N.side) ∧
      IsCompact K ∧ K ⊆ manifoldInterior 3 N.carrier ∧
      Pairwise (fun a b => Disjoint (U' a) (U' b)) ∧
      (∀ a, ∃ (G' : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (σ : Fin G'.numEdges × Bool ≃ Bool × Fin 3),
        G'.IsYGraph ∧ G'.IsSurgeryTube (U' a) fun x => κ' (a, σ x)) ∧
      (∀ (p : Finset (Fin (k + 1))) (R : Cobordism g f),
        M.IsSurgeryAlong P (fun x : (Σ a : p, Fin (G a).numEdges × Bool) => κ x.1 x.2) R →
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => κ' (x.1, x.2)) R) ∧
      (∀ a : Fin k, Disjoint (i '' (P.map '' U' a.castSucc)) (range J)) ∧
      ∀ c, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1,
        jN (capPiece.map (standardTube c q)) ∈ K ∧
          J (jN (capPiece.map (standardTube c q))) = i (P.map (κ' (Fin.last k, c) q)) := by
  classical
  have hM := M.isTopologicalManifold
  have hX := X.isTopologicalManifold
  have := hX.t2Space
  have := hM.t2Space
  have := M.compactSpace
  choose E U' κ' σ s hE hEU hEc hY hU' hEκ heq using fun a => P.exists_engulfing (hG a).1 (hG a).2
  have hEd : Pairwise fun a b => Disjoint (E a '' modelOpen) (E b '' modelOpen) := fun a b hab =>
    ((disjoint_image_iff P.isOrientedPiece.1.injective).2 (hd hab)).mono (hEU a) (hEU b)
  have hEi : ∀ a, E a '' modelOpen ⊆ manifoldInterior 3 M.carrier := fun a x hx => by
    obtain ⟨y, -, rfl⟩ := hEU a hx
    obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 y
    exact hint
  -- the compact part of the cap which holds the solid tori
  set W := ⋃ c, standardTube c '' ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hWc : IsCompact W := isCompact_iUnion_standardTube
  have hce := isOpenEmbedding_capEmbedding.continuous
  set K₀ : Set Space := (fun w => (capHomeomorph (capEmbedding w) : Space)) '' W
  have hK₀ : IsCompact K₀ := hWc.image
    (continuous_subtype_val.comp (capHomeomorph.continuous.comp hce))
  have hpre : ∀ w, (capHomeomorph (capEmbedding w) : Space) = regionPreimage w := fun w =>
    congrArg Subtype.val (capHomeomorph.apply_symm_apply _)
  have hK₀i : K₀ ⊆ interior (standardHandlebody 3) := by
    rintro _ ⟨w, -, rfl⟩
    show (capHomeomorph (capEmbedding w) : Space) ∈ _
    rw [hpre]
    exact (regionPreimage w).2
  obtain ⟨J, hJ, hJb, hJs, hJp, hJK, hJo⟩ := exists_modelEmbedding M (Fin.last k) hE hEc hEi hEd
    hi hj hcov hm ht hbo hu hdn hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂ hK₀ hK₀i
  have hjNi := (isOpenEmbedding_interior_of_injective N.isTopologicalManifold
    (X := handlebodyRegion) (fun d => by
      have : Nonempty handlebodyRegion := ⟨d⟩
      exact ⟨handlebodyRegion.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
    (jN.continuous.comp hce) (hjN.injective.comp isOpenEmbedding_capEmbedding.injective)).2
  refine ⟨J, (jN ∘ capEmbedding) '' W, U', fun x => κ' x.1 x.2, hJ, hJb, hJs, hJp,
    hWc.image (jN.continuous.comp hce), ?_, ?_, fun a => ?_, fun p R hR => ?_, fun a => ?_,
    fun c q hq => ⟨⟨_, mem_iUnion.2 ⟨c, q, hq, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨w, -, rfl⟩
    exact hjNi w
  · exact fun a b hab => (disjoint_image_iff P.isOrientedPiece.1.injective).1
      ((hEd hab).mono ((hU' a).trans (image_mono modelCore_subset_modelOpen))
        ((hU' b).trans (image_mono modelCore_subset_modelOpen)))
  · obtain ⟨G', σ', hG', hκ'⟩ := hY a
    exact ⟨G', σ', hG', hκ'⟩
  · let ρ : p × (Bool × Fin 3) ≃ Σ a : p, Fin (G a).numEdges × Bool :=
      (Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun a : p => σ a)
    exact ((IsSurgeryRelBoundary.reindex ρ hR).turn fun x => s x.1 x.2).congr fun x q hq =>
      congrArg P.map (heq x.1 x.2 ⟨hq.1, Metric.ball_subset_closedBall hq.2⟩)
  · exact (hJo a.castSucc (Fin.castSucc_lt_last a).ne).mono_left (image_mono (hU' _))
  · have hw : standardTube c q ∈ W := mem_iUnion.2 ⟨c, q, hq, rfl⟩
    refine (hJK (capEmbedding (standardTube c q)) ⟨_, hw, rfl⟩).trans (congrArg i ?_)
    exact (congrArg (E (Fin.last k)) ((congrArg capPlace (hpre _)).trans
      ((capPlace_regionPreimage _).trans (coe_standardTube c q)))).trans (hEκ (Fin.last k) c q)

end FiniteTypeFoundations.Cobordism

end
