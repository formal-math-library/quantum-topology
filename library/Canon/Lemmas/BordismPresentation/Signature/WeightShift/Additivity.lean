/-
The signatures of the parts of an interior sum.
-/
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.SeamClosed
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.Cut
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.InteriorSum
import Canon.Lemmas.Manifold.SignatureInUniv

/-!
# The signatures of the parts of an interior sum

The sum of a bounding 4-manifold with a closed manifold `Q` of signature `σ` at a ball has, over
an open and closed part of the summand, signature that of the part, plus `σ` if the part contains
the ball.  Each bounding manifold is placed in a closed manifold, its double, and cut there along
the boundary of the part and along the neck.

## Main results

* `BordismB.Bounding.signature_eq_signatureIn_part`: a part in a closed manifold.
* `BordismB.Bounding.IsSum.signature_eq`: the signatures of the parts of a sum.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace AlgebraicTopology Metric
open BordismPresentation.SignatureLayer

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V}

/-- The signature of an open and closed part of a bounding manifold, in a closed manifold into
which the bounding manifold is mapped. -/
theorem signature_eq_signatureIn_part (hE : finrank ℝ E = 3) (W : Bounding I P o)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v)
    (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)
    {k : W.carrier → V} (hkc : Continuous k) (hki : Injective k)
    (hkd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k w ∧
      W.orientation.PreservesAt oV k w)
    {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier)) {s : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s) :
    s = signatureIn hO (k := 1 + 1) rfl (k '' ((U : Set W.carrier) ∩ W.core)) := by
  have : IsManifold ((𝓡∂ 1).prod I) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hU₁ : IsManifold ((𝓡∂ 1).prod I) 1 U := IsManifold.of_le (n := ∞) (by simp)
  have hcore : ∀ u : U, u ∈ (W.restrict U hU).core ↔ (u : W.carrier) ∈ W.core := fun u => by
    refine not_congr ?_
    show u ∈ ((𝓡∂ 1).prod I).boundary U ↔ _
    rw [ModelWithCorners.boundary_open]
    rfl
  have hp : ∀ w : U, (w : W.carrier) ∈ W.core →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (k ∘ (Subtype.val : U → W.carrier))
          w ∧
        (W.orientation.restrictOpens U).PreservesAt oV (k ∘ (Subtype.val : U → W.carrier)) w :=
    fun w hw =>
    ⟨(Manifold.isLocalDiffeomorph_subtype_val U w).comp _ _ (hkd _ hw).1,
      Manifold.Orientation.PreservesAt.comp (hkd _ hw).2 (W.orientation.restrictOpens_preserves U w)
        ((hkd _ hw).1.mdifferentiableAt (by simp))
        ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U w).mdifferentiableAt (by simp))⟩
  let j : C((W.restrict U hU).carrier, V) :=
    ⟨k ∘ (Subtype.val : U → W.carrier), hkc.comp continuous_subtype_val⟩
  have hd : ∀ w ∈ (W.restrict U hU).core,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j w ∧
        (W.restrict U hU).orientation.PreservesAt oV j w := fun w hw => hp w ((hcore w).1 hw)
  have himg : j '' (W.restrict U hU).core = k '' ((U : Set W.carrier) ∩ W.core) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.1, ⟨u.2, (hcore u).1 hu⟩, rfl⟩
    · rintro ⟨w, ⟨hwU, hw⟩, rfl⟩
      exact ⟨⟨w, hwU⟩, (hcore _).2 hw, rfl⟩
  rw [signature_eq_sigPos_sub_sigNeg (W.restrict U hU) hE hV hO _ j
    (hki.comp Subtype.val_injective) hd hs, himg]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The signature of a closed manifold is that of the whole manifold as a part of itself. -/
theorem signatureIn_univ_of_isSignature
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v)
    (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)
    {s : ℤ} (hs : Manifold.IsSignature 1 oV s) :
    signatureIn hO (k := 1 + 1) rfl univ = s :=
  have : BoundarylessManifold ((𝓡∂ 1).prod I) V := ⟨@hV⟩
  hs.eq_signatureIn_univ hO

/-- Every part of a bounding manifold lies in a closed manifold which is cut into it and the rest
along a set moving into the rest. -/
theorem exists_cut_double [BoundarylessManifold I P] (hE : finrank ℝ E = 3) (W : Bounding I P o)
    (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier)) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V)
      (_ : IsManifold ((𝓡∂ 1).prod I) ∞ V) (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V)
      (k : W.carrier → V) (C N₀ : Set V) (G₀ : C(unitInterval × N₀, V)),
      (∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) ∧
      IsOrientation (fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x) ∧
      (Continuous k ∧ Injective k ∧
        ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k w ∧
          W.orientation.PreservesAt oV k w) ∧
      (IsOpen (k '' ((U : Set W.carrier) ∩ W.core)) ∧ IsOpen C ∧ IsOpen N₀) ∧
      k '' ((U : Set W.carrier) ∩ W.core) ∪ C ∪ N₀ = univ ∧
      Disjoint (k '' ((U : Set W.carrier) ∩ W.core)) C ∧
      (∀ x : N₀, G₀ (0, x) = x) ∧ ∀ x : N₀, G₀ (1, x) ∈ C := by
  obtain ⟨V, _, _, _, _, _, _, oV, k, k', ⟨hkc, hkc'⟩, ⟨hki, hki'⟩, ⟨hcov, hagree⟩, hkd, hkd',
    hseam, -⟩ := W.exists_isSeamGluing W (Diffeomorph.refl I P ∞) fun x => o.preservesAt_id x
  have hbd : ∀ {a}, a ∈ W.core → a ∉ W.collar '' {p | p.1.1 0 = 0} := fun ha h =>
    ha (W.boundary_eq.ge h)
  have hbd' : ∀ {a}, a ∈ W.core →
      a ∉ (W.collar ∘ Prod.map id (Diffeomorph.refl I P ∞)) '' {p | p.1.1 0 = 0} := by
    rintro a ha ⟨p, hp, rfl⟩
    exact hbd ha ⟨p, hp, rfl⟩
  have hcore : IsOpen (W.core : Set W.carrier) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  have hopen : ∀ A ⊆ W.core, IsOpen A → IsOpen (k '' A) := fun A hA hAo =>
    IsLocalDiffeomorphAt.isOpen_image_of_forall hAo fun w hw => (hkd w (hbd (hA hw))).1
  have hopen' : ∀ A ⊆ W.core, IsOpen A → IsOpen (k' '' A) := fun A hA hAo =>
    IsLocalDiffeomorphAt.isOpen_image_of_forall hAo fun w hw => (hkd' w (hbd' (hA hw))).1
  have hne : ∀ {a b}, a ∈ W.core → k a ≠ k' b := fun {a b} ha e => by
    obtain ⟨y, rfl, -⟩ := (hagree a b).1 e
    exact ha ((W.collar_mem_boundary_iff _ y).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  set b := seamBicollar W.collar (W.collar ∘ Prod.map id (Homeomorph.refl P)) k k'
  have hb : Topology.IsOpenEmbedding b := isOpenEmbedding_seamBicollar W W (Homeomorph.refl P) k k'
    hkc hkc' hki hki' hagree hopen hopen' fun x => ((hseam x).map_nhds_eq').ge
  let e : ℝ × P ≃ₜ range b := hb.isEmbedding.toHomeomorph
  let F : C(unitInterval × (ℝ × P), V) :=
    ⟨fun q => b ((1 - (q.1 : ℝ)) * q.2.1 + (q.1 : ℝ) * 1, q.2.2), hb.continuous.comp (by fun_prop)⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oV, k,
    k '' ((U : Set W.carrier)ᶜ ∩ W.core) ∪ k' '' W.core, range b,
    F.comp ((ContinuousMap.id unitInterval).prodMap (e.symm : C(range b, ℝ × P))),
    fun v => BoundarylessManifold.isInteriorPoint,
    Manifold.isOrientation_isLocalCycleAt oV (finrank_model hE) (by norm_num)
      fun v => BoundarylessManifold.isInteriorPoint,
    ⟨hkc, hki, fun w hw => hkd w (hbd hw)⟩,
    ⟨hopen _ inter_subset_right (U.2.inter hcore), (hopen _ inter_subset_right
      (hU.isOpen_compl.inter hcore)).union (hopen' _ subset_rfl hcore), hb.isOpen_range⟩,
    ?_, ?_, fun x => ?_, fun x => ?_⟩
  · refine eq_univ_of_forall fun v => ?_
    rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · by_cases ha : a ∈ W.core
      · by_cases haU : a ∈ U
        · exact Or.inl (Or.inl ⟨a, ⟨haU, ha⟩, rfl⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨a, ⟨haU, ha⟩, rfl⟩))
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := W.boundary_eq.le (not_not.1 ha)
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ht
        refine Or.inr ⟨(0, y), ?_⟩
        simp [b, seamBicollar]
    · by_cases ha : a ∈ W.core
      · exact Or.inl (Or.inr (Or.inr ⟨a, ha, rfl⟩))
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := W.boundary_eq.le (not_not.1 ha)
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ht
        refine Or.inr ⟨(0, y), ?_⟩
        rw [show k' (W.collar (Manifold.halfLineMk 0, y)) = k (W.collar (Manifold.halfLineMk 0, y))
          from ((hagree _ _).2 ⟨y, rfl, rfl⟩).symm]
        simp [b, seamBicollar]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨haU, ha⟩, rfl⟩ (⟨a', ⟨ha'U, -⟩, e'⟩ | ⟨a', -, e'⟩)
    exacts [ha'U (hki e' ▸ haU), hne ha e'.symm]
  all_goals obtain ⟨q, rfl⟩ := e.surjective x
  · show F (0, e.symm (e q)) = (e q : V)
    rw [e.symm_apply_apply]
    show b ((1 - ((0 : unitInterval) : ℝ)) * q.1 + ((0 : unitInterval) : ℝ) * 1, q.2) = b q
    simp
  · refine Or.inr ⟨W.collar (Manifold.halfLineMk 1, q.2), W.collar_mem_core one_pos _, ?_⟩
    show _ = F (1, e.symm (e q))
    rw [e.symm_apply_apply]
    show _ = b ((1 - ((1 : unitInterval) : ℝ)) * q.1 + ((1 : unitInterval) : ℝ) * 1, q.2)
    simp [b, seamBicollar]

variable {W W' : Bounding I P o}
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Q] [IsManifold ((𝓡∂ 1).prod I) ∞ Q]
  {oQ : Manifold.Orientation ((𝓡∂ 1).prod I) Q}
  {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → Q}
  {j₁ : W.carrier → W'.carrier} {j₂ : Q → W'.carrier}

/-- **The signature of a part of a sum** is that of the part of the summand, plus that of the
closed summand if the part contains the ball. -/
theorem IsSum.signature_eq [BoundarylessManifold I P] (hE : finrank ℝ E = 3)
    (hsum : IsSum oQ W W' i₁ i₂ j₁ j₂) (hQ : ∀ q : Q, ((𝓡∂ 1).prod I).IsInteriorPoint q) {σ : ℤ}
    (hσ : Manifold.IsSignature 1 oQ σ) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hUU' : (U' : Set W'.carrier) = sumPart i₁ i₂ j₁ j₂ U) {s s' : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s)
    (hs' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s') :
    (i₁ 0 ∈ U → s' = s + σ) ∧ (i₁ 0 ∉ U → s' = s) := by
  have hUc : IsClopen (U : Set W.carrier) := ⟨hU, U.2⟩
  have hU' : IsClosed (U' : Set W'.carrier) := hUU' ▸ (hsum.isClopen_sumPart hUc).1
  obtain ⟨V, _, _, _, _, _, oV, k, C, N, G, hV, hO, ⟨hkc, hki, hkd⟩, ⟨hA, hC, hN⟩, hcov, hAC, h0,
    h1⟩ := exists_cut_double hE W U hU
  obtain ⟨V', _, _, _, _, _, oV', a, C', N', G', hV', hO', ⟨hac, hai, had⟩, ⟨hA', hC', hN'⟩, hcov',
    hAC', h0', h1'⟩ := exists_cut_double hE W' U' hU'
  have hes := signature_eq_signatureIn_part hE W hV hO hkc hki hkd hU hs
  have hes' := signature_eq_signatureIn_part hE W' hV' hO' hac hai had hU' hs'
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 4 := finrank_model hE
  have hball := mem_iff_center_mem hsum.left.contMDiff.continuous hUc
  -- the pieces of `W` off the ball, in the two closed manifolds
  have hj : ∀ {x}, x ∈ W.core → x ≠ i₁ 0 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (a ∘ j₁) x ∧
        W.orientation.PreservesAt oV' (a ∘ j₁) x := fun {x} hx hx0 => by
    obtain ⟨hd, ho⟩ := hsum.smooth₁ x hx0
    obtain ⟨hd', ho'⟩ := had _ ((hsum.mem_core_iff hx0).2 hx)
    exact ⟨hd.comp _ _ hd', ho'.comp ho (hd'.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))⟩
  have himage : ∀ Y : Set W.carrier, IsOpen Y → Y ⊆ W.core ∩ {i₁ 0}ᶜ →
      signatureIn hO (k := 1 + 1) rfl (k '' Y) =
        signatureIn hO' (k := 1 + 1) rfl ((a ∘ j₁) '' Y) := fun Y hY hsub =>
    signatureIn_image_eq hm (by norm_num) rfl even_two (oX := W.orientation) hO hO' hY
      (fun x hx => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
        (hsub hx).1)
      hki.injOn (fun x hx => hkd x (hsub hx).1)
      (fun x hx y hy e => hsum.injOn₁ (hsub hx).2 (hsub hy).2 (hai e))
      fun x hx => hj (hsub hx).1 (hsub hx).2
  have hcoreW : IsOpen (W.core : Set W.carrier) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  constructor <;> intro hp
  swap
  · -- the ball is outside
    have hsub : (U : Set W.carrier) ∩ W.core ⊆ W.core ∩ {i₁ 0}ᶜ := fun x hx =>
      ⟨hx.2, fun e => hp (e ▸ hx.1)⟩
    have he : (a ∘ j₁) '' ((U : Set W.carrier) ∩ W.core) =
        a '' ((U' : Set W'.carrier) ∩ W'.core) := by
      rw [image_comp, hUU']
      congr 1
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨Or.inl ⟨x, ⟨hx.1, (hsub hx).2⟩, rfl⟩, (hsum.mem_core_iff (hsub hx).2).2 hx.2⟩
      · rintro _ ⟨⟨x, ⟨hxU, hx⟩, rfl⟩ | ⟨y, ⟨-, hy⟩, -⟩, hz⟩
        exacts [⟨x, ⟨hxU, (hsum.mem_core_iff hx).1 hz⟩, rfl⟩, absurd hy hp]
    rw [hes, hes', ← he, himage _ (U.isOpen.inter hcoreW) hsub]
  -- the ball is inside
  let c : EuclideanSpace ℝ (Fin 4) := (3 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hc : ‖c‖ = 3 / 2 := by simp [c, norm_smul]
  let D : Opens (EuclideanSpace ℝ (Fin 4)) := ⊤
  let T : Set D := {v | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 2}
  have hT : IsOpen T := isOpen_lt continuous_subtype_val.norm continuous_const
  have hseg : ∀ v ∈ T, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (v : EuclideanSpace ℝ (Fin 4)) + t • c ∈ D := fun _ _ _ _ => trivial
  have hcB : ∀ {X : Type} {i : EuclideanSpace ℝ (Fin 4) → X}, Injective i →
      i c ∉ i '' closedBall 0 1 := by
    rintro X i hi ⟨v, hv, e⟩
    rw [hi e, mem_closedBall_zero_iff, hc] at hv
    norm_num at hv
  have hcpt₁ : ∀ r, IsClosed (i₁ '' closedBall 0 r) := fun r =>
    ((isCompact_closedBall _ r).image hsum.left.contMDiff.continuous).isClosed
  have hcpt₂ : ∀ r, IsClosed (i₂ '' closedBall 0 r) := fun r =>
    ((isCompact_closedBall _ r).image hsum.right.contMDiff.continuous).isClosed
  let Y₁ : Set W.carrier := (U : Set W.carrier) ∩ W.core ∩ (i₁ '' closedBall 0 1)ᶜ
  let Y₂ : Set Q := (i₂ '' closedBall 0 1)ᶜ
  have hY₁ : IsOpen Y₁ := (U.2.inter hcoreW).inter (hcpt₁ 1).isOpen_compl
  have hY₁0 : Y₁ ⊆ W.core ∩ {i₁ 0}ᶜ := fun x hx =>
    ⟨hx.1.2, fun e => hx.2 ⟨0, mem_closedBall_self zero_le_one, e.symm⟩⟩
  have hY₂0 : ∀ {y}, y ∈ Y₂ → y ≠ i₂ 0 := fun hy e =>
    hy ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have hki₁ : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞
      (k ∘ i₁) v := fun v => (hsum.left v).comp _ _ (hkd _ (hsum.mem_core v)).1
  have hιW : Topology.IsOpenEmbedding ((k ∘ i₁) ∘ (Subtype.val : D → _)) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (IsLocalDiffeomorph.contMDiff hki₁).continuous (hki.comp hsum.left_inj)
      (IsLocalDiffeomorph.isOpenMap hki₁)).comp D.2.isOpenEmbedding_subtypeVal
  have hιQ : Topology.IsOpenEmbedding (i₂ ∘ (Subtype.val : D → _)) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hsum.right.contMDiff.continuous
      hsum.right_inj hsum.right.isOpenMap).comp D.2.isOpenEmbedding_subtypeVal
  -- the summand without the ball
  obtain ⟨GW, hGW0, hGW1⟩ := exists_homotopy_image hιW T (g := fun _ => c) continuousOn_const hseg
  have eW : signatureIn hO (k := 1 + 1) rfl (k '' ((U : Set W.carrier) ∩ W.core)) =
      signatureIn hO (k := 1 + 1) rfl (k '' Y₁) := by
    have h := signatureIn_eq_add_of_cut hO (by norm_num) rfl even_two hA hC hN hcov hAC G h0 h1
      (A₁ := k '' Y₁) (A₂ := ∅) (K := k '' (i₁ '' closedBall 0 2))
      (IsLocalDiffeomorphAt.isOpen_image_of_forall hY₁ fun x hx => (hkd x hx.1.2).1)
      isOpen_empty (hιW.isOpenMap _ hT)
      (((isCompact_closedBall _ 2).image hsum.left.contMDiff.continuous).image hkc).isClosed
      ?_ (disjoint_empty _) ?_ ?_ GW hGW0 fun x => ?_
    · rw [h, signatureIn_empty hO (by norm_num) rfl, add_zero]
    · rw [union_empty]
      refine Subset.antisymm (union_subset (image_mono inter_subset_left) ?_) ?_
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨i₁ v.1, ⟨(hball _).2 hp, hsum.mem_core _⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxB : x ∈ i₁ '' closedBall 0 1
        · obtain ⟨v, hv, rfl⟩ := hxB
          exact Or.inr ⟨⟨v, trivial⟩, (mem_closedBall_zero_iff.1 hv).trans_lt one_lt_two, rfl⟩
        · exact Or.inl ⟨x, ⟨hx, hxB⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, ⟨v.1, mem_closedBall_zero_iff.2 (le_of_lt hv), rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
      exact ⟨i₁ v, ⟨(hball _).2 hp, hsum.mem_core _⟩, rfl⟩
    · obtain ⟨v, -, hv, -, hv'⟩ := hGW1 x
      exact Or.inl ⟨i₁ c, ⟨⟨(hball _).2 hp, hsum.mem_core _⟩, hcB hsum.left_inj⟩, hv'.symm⟩
  -- the closed summand without the ball
  have hOQ : IsOrientation fun (z : singularChain Q 4) x => Manifold.IsLocalCycleAt oQ z x :=
    Manifold.isOrientation_isLocalCycleAt oQ hm (by norm_num) hQ
  obtain ⟨GQ, hGQ0, hGQ1⟩ := exists_homotopy_image hιQ T (g := fun _ => c) continuousOn_const hseg
  have eQ : σ = signatureIn hOQ (k := 1 + 1) rfl Y₂ := by
    rw [← signatureIn_univ_of_isSignature hQ hOQ hσ]
    refine signatureIn_univ_eq hOQ (by norm_num) rfl even_two (hcpt₂ 1).isOpen_compl
      (hιQ.isOpenMap _ hT) (eq_univ_of_forall fun y => ?_) GQ hGQ0 fun x => ?_
    · by_cases hy : y ∈ Y₂
      · exact Or.inl hy
      · obtain ⟨v, hv, rfl⟩ := not_not.1 hy
        exact Or.inr ⟨⟨v, trivial⟩, (mem_closedBall_zero_iff.1 hv).trans_lt one_lt_two, rfl⟩
    · obtain ⟨v, -, h, -, hv'⟩ := hGQ1 x
      rw [hv']
      exact hcB hsum.right_inj
  have hj₂ : ∀ y ∈ Y₂, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (a ∘ j₂) y ∧
      oQ.PreservesAt oV' (a ∘ j₂) y := fun y hy => by
    obtain ⟨hd, ho⟩ := hsum.smooth₂ y (hY₂0 hy)
    have hcy : j₂ y ∈ W'.core := fun hb =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (j₂ y)).1
        ((hd.isInteriorPoint_iff (by simp)).1 (hQ y)) hb
    obtain ⟨hd', ho'⟩ := had _ hcy
    exact ⟨hd.comp _ _ hd', ho'.comp ho (hd'.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))⟩
  have eQ' : σ = signatureIn hO' (k := 1 + 1) rfl ((a ∘ j₂) '' Y₂) := by
    have h := signatureIn_image_eq hm (by norm_num) (rfl : (1 + 1) + (1 + 1) = 4) even_two
      (oX := oQ) hOQ hO' (hcpt₂ 1).isOpen_compl (fun y _ => hQ y) (f := id) (injOn_id _)
      (fun y _ => ⟨?_, ?_⟩) (fun x hx y hy e => hsum.injOn₂ (hY₂0 hx) (hY₂0 hy) (hai e)) hj₂
    · rw [image_id] at h
      exact eQ.trans h
    · exact (Diffeomorph.refl ((𝓡∂ 1).prod I) Q ∞).isLocalDiffeomorph y
    · exact Manifold.Orientation.preservesAt_id oQ y
  -- the neck
  let R : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hιN : Topology.IsOpenEmbedding ((a ∘ j₁ ∘ i₁) ∘ (Subtype.val : R → _)) := by
    have hl : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞
        ((a ∘ j₁ ∘ i₁) ∘ (Subtype.val : R → EuclideanSpace ℝ (Fin 4))) := fun v =>
      ((Manifold.isLocalDiffeomorph_subtype_val R v).comp _ _ (hsum.left v.1)).comp _ _
        (hj (hsum.mem_core _) fun e => v.2 (hsum.left_inj e)).1
    exact .of_continuous_injective_isOpenMap hl.contMDiff.continuous (fun u v e => Subtype.ext
      (hsum.left_inj (hsum.injOn₁ (fun e' => u.2 (hsum.left_inj e'))
        (fun e' => v.2 (hsum.left_inj e')) (hai e)))) hl.isOpenMap
  let A : Set R := {v | 1 / 2 < ‖(v : EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 2}
  have hA0 : IsOpen A := (isOpen_lt continuous_const continuous_subtype_val.norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  let K : Set R := {v | 1 / 2 ≤ ‖(v : EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2}
  have hK : IsCompact K := by
    have e : Subtype.val '' K = closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 \ ball 0 (1 / 2) := by
      ext v
      constructor
      · rintro ⟨v, ⟨h, h'⟩, rfl⟩
        exact ⟨mem_closedBall_zero_iff.2 h', fun hb => absurd (mem_ball_zero_iff.1 hb) h.not_gt⟩
      · rintro ⟨h, h'⟩
        have h'' : 1 / 2 ≤ ‖v‖ := not_lt.1 fun hb => h' (mem_ball_zero_iff.2 hb)
        refine ⟨⟨v, fun h0 => ?_⟩, ⟨h'', mem_closedBall_zero_iff.1 h⟩, rfl⟩
        rw [mem_singleton_iff.1 h0, norm_zero] at h''
        norm_num at h''
    rw [Subtype.isCompact_iff, e]
    exact (isCompact_closedBall _ 2).diff isOpen_ball
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v => (3 / 2 / ‖v‖) • v
  have hgn : ∀ v : R, ‖g v‖ = 3 / 2 := fun v => by
    have : ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ this]
  have hg : ContinuousOn g (Subtype.val '' A) := by
    refine ContinuousOn.smul (continuousOn_const.div continuous_norm.continuousOn ?_)
      continuousOn_id
    rintro _ ⟨v, -, rfl⟩
    exact norm_ne_zero_iff.2 v.2
  obtain ⟨GN, hGN0, hGN1⟩ := exists_homotopy_image hιN A hg fun v hv t ht => by
    show (1 - t) • (v : EuclideanSpace ℝ (Fin 4)) + t • g v ∈ ({0}ᶜ : Set _)
    rw [smul_smul, ← add_smul, mem_compl_iff, mem_singleton_iff, smul_eq_zero, not_or]
    refine ⟨ne_of_gt ?_, v.2⟩
    have hn : 0 < ‖(v : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 v.2
    rcases ht.1.eq_or_lt with rfl | ht0
    · norm_num
    · have := mul_pos ht0 (div_pos (by norm_num : (0 : ℝ) < 3 / 2) hn)
      nlinarith [ht.2]
  have hinv : ∀ {v : EuclideanSpace ℝ (Fin 4)}, v ≠ 0 →
      EuclideanGeometry.inversion 0 1 v ≠ 0 ∧
        j₁ (i₁ (EuclideanGeometry.inversion 0 1 v)) = j₂ (i₂ v) := fun {v} hv => by
    have h0 : EuclideanGeometry.inversion 0 1 v ≠ 0 := fun e =>
      hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
    exact ⟨h0, (hsum.eq_iff _ _ (fun e => h0 (hsum.left_inj e))
      (fun e => hv (hsum.right_inj e))).2
      ⟨_, h0, rfl, by rw [EuclideanGeometry.inversion_inversion 0 one_ne_zero]⟩⟩
  have eN := signatureIn_eq_add_of_cut hO' (by norm_num) rfl even_two hA' hC' hN' hcov' hAC' G' h0'
    h1' (A₁ := (a ∘ j₁) '' Y₁) (A₂ := (a ∘ j₂) '' Y₂) (N₁ := ((a ∘ j₁ ∘ i₁) ∘ Subtype.val) '' A)
    (K := ((a ∘ j₁ ∘ i₁) ∘ Subtype.val) '' K)
    (IsLocalDiffeomorphAt.isOpen_image_of_forall hY₁ fun x hx =>
      (hj (hY₁0 hx).1 (hY₁0 hx).2).1)
    (IsLocalDiffeomorphAt.isOpen_image_of_forall (hcpt₂ 1).isOpen_compl fun y hy => (hj₂ y hy).1)
    (hιN.isOpenMap _ hA0) (hK.image hιN.continuous).isClosed ?_ ?_
    (image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩) ?_ GN hGN0 fun x => ?_
  · rw [hes', eN, ← himage _ hY₁ hY₁0, ← eQ', ← eW, ← hes]
  · rw [hUU']
    refine Subset.antisymm ?_ ?_
    · rintro _ ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨v, -, rfl⟩)
      · exact ⟨_, ⟨Or.inl ⟨x, ⟨hx.1.1, (hY₁0 hx).2⟩, rfl⟩,
          (hsum.mem_core_iff (hY₁0 hx).2).2 hx.1.2⟩, rfl⟩
      · exact ⟨_, ⟨Or.inr ⟨y, ⟨hY₂0 hy, hp⟩, rfl⟩, fun hb =>
          (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (j₂ y)).1
            (((hsum.smooth₂ y (hY₂0 hy)).1.isInteriorPoint_iff (by simp)).1 (hQ y)) hb⟩, rfl⟩
      · have hv0 : i₁ v.1 ≠ i₁ 0 := fun e => v.2 (hsum.left_inj e)
        exact ⟨_, ⟨Or.inl ⟨_, ⟨(hball _).2 hp, hv0⟩, rfl⟩,
          (hsum.mem_core_iff hv0).2 (hsum.mem_core _)⟩, rfl⟩
    · have hfar : ∀ {v : EuclideanSpace ℝ (Fin 4)}, v ≠ 0 → ‖v‖ ≤ 1 / 2 →
          2 ≤ ‖EuclideanGeometry.inversion 0 1 v‖ := fun {v} hv h => by
        rw [norm_inversion_zero, le_div_iff₀ (norm_pos_iff.2 hv)]
        linarith
      rintro _ ⟨z, ⟨⟨x, ⟨hxU, hx⟩, rfl⟩ | ⟨y, ⟨hy, -⟩, rfl⟩, hz⟩, rfl⟩
      · by_cases hxB : x ∈ i₁ '' closedBall 0 1
        · obtain ⟨v, hv, rfl⟩ := hxB
          have hv0 : v ≠ 0 := fun e => hx (e ▸ rfl)
          rcases lt_or_ge (1 / 2) ‖v‖ with h | h
          · exact Or.inr ⟨⟨v, hv0⟩, ⟨h, (mem_closedBall_zero_iff.1 hv).trans_lt one_lt_two⟩, rfl⟩
          · refine Or.inl (Or.inr ⟨i₂ (EuclideanGeometry.inversion 0 1 v), ?_, ?_⟩)
            · rintro ⟨w, hw, e⟩
              rw [hsum.right_inj e, mem_closedBall_zero_iff] at hw
              linarith [hfar hv0 h]
            · show a _ = a _
              rw [← (hinv ((hinv hv0).1)).2, EuclideanGeometry.inversion_inversion 0 one_ne_zero]
        · exact Or.inl (Or.inl ⟨x, ⟨⟨hxU, (hsum.mem_core_iff hx).1 hz⟩, hxB⟩, rfl⟩)
      · by_cases hyB : y ∈ i₂ '' closedBall 0 1
        · obtain ⟨v, hv, rfl⟩ := hyB
          have hv0 : v ≠ 0 := fun e => hy (e ▸ rfl)
          obtain ⟨h0, e⟩ := hinv hv0
          have h1 : 1 ≤ ‖EuclideanGeometry.inversion 0 1 v‖ := by
            rw [norm_inversion_zero, le_div_iff₀ (norm_pos_iff.2 hv0)]
            linarith [mem_closedBall_zero_iff.1 hv]
          rcases lt_or_ge ‖EuclideanGeometry.inversion 0 1 v‖ 2 with h | h
          · exact Or.inr ⟨⟨_, h0⟩, ⟨by linarith, h⟩, congrArg a e⟩
          · refine Or.inl (Or.inl ⟨_, ⟨⟨(hball _).2 hp, hsum.mem_core _⟩, ?_⟩, congrArg a e⟩)
            rintro ⟨w, hw, e'⟩
            rw [hsum.left_inj e', mem_closedBall_zero_iff] at hw
            linarith
        · exact Or.inl (Or.inr ⟨y, hyB, rfl⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨v, hv0, rfl, rfl⟩ := (hsum.eq_iff x y (hY₁0 hx).2 (hY₂0 hy)).1 (hai e).symm
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    have h1 : 1 < ‖v‖ := not_le.1 fun h => hx.2 ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [norm_inversion_zero, div_le_one (by linarith)]
    exact h1.le
  · rintro _ ⟨v, -, rfl⟩
    rw [hUU']
    have hv0 : i₁ v.1 ≠ i₁ 0 := fun e => v.2 (hsum.left_inj e)
    exact ⟨_, ⟨Or.inl ⟨_, ⟨(hball _).2 hp, hv0⟩, rfl⟩,
      (hsum.mem_core_iff hv0).2 (hsum.mem_core _)⟩, rfl⟩
  · obtain ⟨v, -, h, -, hv'⟩ := hGN1 x
    refine Or.inl ⟨i₁ (g v), ⟨⟨(hball _).2 hp, hsum.mem_core _⟩, ?_⟩, hv'.symm⟩
    rintro ⟨w, hw, e⟩
    rw [hsum.left_inj e, mem_closedBall_zero_iff, hgn] at hw
    norm_num at hw

end BordismB.Bounding
