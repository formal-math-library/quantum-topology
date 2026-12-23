/-
A setting with one more handle outside of a word.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation

/-!
# A word with one more handle

The setting of a word has a setting one genus up which off a closed disc is the old one: the old
curves and the word, moved off the disc by narrowing, are lifted, and the new pair of curves lies
over the disc.  So the substitution of the new word is the old one with two letters kept.

## Main definitions

* `ConjectureProofs.Semiclassical.HandleExtension`: the data.

## Main results

* `ConjectureProofs.Semiclassical.exists_handleExtension_at`: the disc near a given point.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon

/-- A setting of one genus more than `s` which is `s` off a closed disc, with the word `w` moved
off the disc and lifted. -/
structure HandleExtension {g : ℕ} (s : LayeredSetting g)
    (w : List (SignedBand s.surface.carrier)) where
  /-- A plane in the surface. -/
  plane : EuclideanSpace ℝ (Fin 2) → s.surface.carrier
  isLocalDiffeomorph_plane : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ plane
  injective_plane : Injective plane
  /-- The size of the disc. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The setting one genus up. -/
  setting : LayeredSetting (g + 1)
  /-- The lift of the surface off the disc. -/
  lift : s.surface.carrier → setting.surface.carrier
  injOn_lift : InjOn lift (bentOutside plane radius)
  isLocalDiffeomorphAt_lift : ∀ p ∈ bentOutside plane radius,
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ lift p
  preservesOrientationAt_lift : ∀ p ∈ bentOutside plane radius,
    PreservesOrientationAt s.surface.orientation setting.surface.orientation lift p
  collar_lift : ∀ p ∈ bentOutside plane radius, ∀ t,
    setting.collar.toFun (lift p, t) = s.collar.toFun (p, t)
  low_subset : ∀ i, (s.low.curve i).range ⊆ bentOutside plane radius
  high_subset : ∀ i, (s.high.curve i).range ⊆ bentOutside plane radius
  low_succ : ∀ (i : Fin g) t, setting.low.curve i.succ t = lift (s.low.curve i t)
  high_succ : ∀ (i : Fin g) t, setting.high.curve i.succ t = lift (s.high.curve i t)
  low_zero : Disjoint (setting.low.curve 0).range (lift '' bentOutside plane radius)
  high_zero : Disjoint (setting.high.curve 0).range (lift '' bentOutside plane radius)
  /-- The word moved off the disc. -/
  moved : List (SignedBand s.surface.carrier)
  moved_cores : List.Forall₂
    (fun b b' => (∀ x, b'.band (x, 0) = b.band (x, 0)) ∧ b'.sign = b.sign) w moved
  isGoodWord_moved : s.IsGoodWord moved
  moved_subset : ∀ b ∈ moved, range b.band ⊆ bentOutside plane radius
  moved_isotopic : ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧
    ⇑(TwistWord.toDiffeomorph moved) = h ∘ TwistWord.toDiffeomorph w
  /-- The lifted word. -/
  word : List (SignedBand setting.surface.carrier)
  isPushedWord : IsPushedWord lift moved word
  isGoodWord : setting.IsGoodWord word

variable {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F']

/-- The lift of a positive band in the outside is positive. -/
private theorem isPositive_levelLift [T2Space F] [Nonempty F']
    {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ} {k : F' → F × ℝ}
    (K : IsLevelMap π h B k) {o : ManifoldOrientation (𝓡 2) F}
    {o' : ManifoldOrientation (𝓡 2) F'}
    (hι : ∀ p ∈ bentOutside π B, PreservesOrientationAt o o' (outsideLift k) p)
    {b : SignedBand F} (hb : range b.band ⊆ bentOutside π B) (hbo : b.IsPositive o)
    {b' : SignedBand F'} (hband : b'.band = outsideLift k ∘ b.band) : b'.IsPositive o' :=
      fun p => by
  have hp : b.band p ∈ bentOutside π B := hb (mem_range_self p)
  have hd : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (outsideLift k ∘ b.band) p =
      (differential (𝓡 2) (𝓡 2) (outsideLift k) (b.band p)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p) :=
    mfderiv_comp p ((K.isLocalDiffeomorphAt_lift hp).mdifferentiableAt (by simp))
      (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
  rw [hband, hd]
  exact PreservesOrientation.comp (hbo p) (hι _ hp)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] in
/-- Curves read along two maps which agree over the outside have one image. -/
private theorem image_levelLift_eq {X : Type*} {k : F' → F × ℝ} [Nonempty F']
    {π : EuclideanSpace ℝ (Fin 2) → F} {B : ℝ} {f : F' → X} {c : F × ℝ → X}
    (hf : ∀ p ∈ bentOutside π B, f (outsideLift k p) = c (p, 0)) {S : Set F}
    (hS : S ⊆ bentOutside π B) : f '' (outsideLift k '' S) = (fun p => c (p, 0)) '' S := by
  rw [image_image]
  exact image_congr fun p hp => hf p (hS hp)

/-- The disc of a bend is moved over a given point into a given neighbourhood of it off curves and
bands narrowed from a word, none of which passes through the point. -/
private theorem exists_moved_plane_at [T2Space F] [CompactSpace F] [ConnectedSpace F]
    {π : EuclideanSpace ℝ (Fin 2) → F} (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π)
    (hi : Injective π) {B : ℝ} (hB : 0 < B) {ι : Type*} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 2) F) (w : List (SignedBand F)) {p : F} {V : Set F}
    (hV : V ∈ 𝓝 p) (hpγ : ∀ i, p ∉ (γ i).range) (hpw : ∀ b ∈ w, p ∉ b.core.range) :
    ∃ (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (W : List (ℝ → SignedBand F)),
      IsCompactlyIsotopicToId (𝓡 2) g ∧ (∀ i, (γ i).range ⊆ bentOutside (g ∘ π) B) ∧
      W.map (· 0) = w ∧
      (∀ A ∈ W, range (A 1).band ⊆ bentOutside (g ∘ π) B) ∧
      (∀ A ∈ W, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
        fun p : ℝ × (ℝ × ℝ) => (A p.1).band p.2) ∧
      (∀ A ∈ W, ∀ r, (A r).sign = (A 0).sign) ∧
      (∀ A ∈ W, ∀ r x, (A r).band (x, 0) = (A 0).band (x, 0)) ∧
      (∀ A ∈ W, ∀ o : ManifoldOrientation (𝓡 2) F, (A 0).IsPositive o → ∀ r, (A r).IsPositive o) ∧
      (∀ A ∈ W, Disjoint (range (A 0).band) V → A 1 = A 0) ∧
      p ∉ bentOutside (g ∘ π) B ∧
      ∃ O : Set F, IsOpen O ∧ (bentOutside (g ∘ π) B)ᶜ ⊆ O ∧ O ⊆ V ∧
        ∀ A ∈ W, Disjoint (range (A 1).band) O := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  let δ : ι ⊕ Fin w.length → SimpleClosedCurve (𝓡 2) F := Sum.elim γ fun j => w[j].core
  have hcl : IsClosed (⋃ i, (δ i).range) := isClosed_iUnion_of_finite fun i => by
    rw [SimpleClosedCurve.range, ← (δ i).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (δ i).contMDiff_toFun.continuous).isClosed
  have hp : p ∈ (⋃ i, (δ i).range)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro (i | j)
    exacts [hpγ i, hpw _ (List.getElem_mem _)]
  obtain ⟨K, hKn, hKsub, hK⟩ := local_compact_nhds
    (inter_mem (hcl.isOpen_compl.mem_nhds hp) hV)
  -- a band off the neighbourhood rests, the others are narrowed
  have hnarrow : ∀ j : Fin w.length, ∃ A : ℝ → SignedBand F,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ (fun p : ℝ × (ℝ × ℝ) => (A p.1).band p.2) ∧
      (∀ r, (A r).sign = w[j].sign) ∧ A 0 = w[j] ∧
      (∀ r x, (A r).band (x, 0) = w[j].band (x, 0)) ∧ range (A 1).band ⊆ Kᶜ ∧
      (∀ o : ManifoldOrientation (𝓡 2) F, w[j].IsPositive o → ∀ r, (A r).IsPositive o) ∧
      (Disjoint (range w[j].band) V → A 1 = w[j]) := fun j => by
    by_cases hd : Disjoint (range w[j].band) V
    · exact ⟨fun _ => w[j], (w[j]).isAnnularBand.contMDiff.comp contMDiff_snd, fun _ => rfl, rfl,
        fun _ _ => rfl, fun x hx hxK => disjoint_left.1 hd hx (hKsub hxK).2, fun _ h _ => h,
        fun _ => rfl⟩
    obtain ⟨v, hv, -, hsub⟩ := ((w[j]).isAnnularBand.isBandOn (w := 1) one_pos).exists_image_subset
      hK.isClosed.isOpen_compl fun x hx => hKsub hx |>.1 (mem_iUnion.2 ⟨.inr j, x, rfl⟩)
    obtain ⟨A, hs, hsign, h0, hcore, hrange, hpos⟩ := SignedBand.exists_narrowing w[j] hv
    exact ⟨A, hs, hsign, h0, hcore, hrange.trans hsub, hpos, fun h => absurd h hd⟩
  choose Bf hs hsign h0 hcore hrange hpos hrest using hnarrow
  set O := connectedComponentIn (interior K) p
  have hpO : p ∈ O := mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hKn)
  have hO : IsOpen O := isOpen_interior.connectedComponentIn
  have hOK : O ⊆ K := (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨G₁, hG₁, hG₁O⟩ := exists_isIsotopicToIdIn_image_subset hπ hi (Real.sqrt (B + 2)) hO hpO
  obtain ⟨G₂, hG₂, hG₂p⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hO
    isPreconnected_connectedComponentIn
    (hG₁O ⟨π 0, ⟨0, mem_closedBall_self (Real.sqrt_nonneg _), rfl⟩, rfl⟩) hpO
  have hG : IsIsotopicToIdIn (𝓡 2) univ (G₂ ∘ G₁) := (hG₂.mono (subset_univ _)).comp hG₁
  obtain ⟨g, hg⟩ := hG.exists_diffeomorph
  have hdisc : (bentOutside (g ∘ π) B)ᶜ ⊆ O := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := not_not.1 hx
    rw [hg]
    refine hG₂.mapsTo (hG₁O ⟨π u, ⟨u, ?_, rfl⟩, rfl⟩)
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (show ‖u‖ ^ 2 ≤ B + 2 from hu)
  have hKO : ∀ x, x ∉ K → x ∈ bentOutside (g ∘ π) B := fun x hx =>
    not_not.1 fun h => hx (hOK (hdisc h))
  refine ⟨g, List.ofFn Bf, hg ▸ hG.isCompactlyIsotopicToId, fun i x hx => hKO x fun hxK =>
    (hKsub hxK).1 (mem_iUnion.2 ⟨.inl i, hx⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    O, hO, hdisc, fun x hx => (hKsub (hOK hx)).2, ?_⟩
  · rw [List.map_ofFn, show (fun A : ℝ → SignedBand F => A 0) ∘ Bf = fun j => w[j] from
      funext h0]
    exact List.ofFn_getElem
  case refine_8 =>
    refine fun h => h ⟨0, ?_, ?_⟩
    · show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ B + 2
      simp; linarith
    · show g (π 0) = p
      rw [hg]
      exact hG₂p
  all_goals
    simp only [List.forall_mem_ofFn_iff]
  · exact fun j => (hrange j).trans fun x hx => hKO x fun hxK => hx hxK
  · exact hs
  · exact fun j r => (hsign j r).trans (hsign j 0).symm
  · exact fun j r x => (hcore j r x).trans (hcore j 0 x).symm
  · exact fun j o ho r => hpos j o (h0 j ▸ ho) r
  · exact fun j h => (hrest j (h0 j ▸ h)).trans (h0 j).symm
  · exact fun j => disjoint_left.2 fun x hx hxO => hrange j hx (hOK hxO)

/-- **The disc of a handle extension may be put round any point off the curves and cores**, in
any neighbourhood of it, with an open set about it missing the moved bands; bands that miss the
neighbourhood are not moved. -/
theorem exists_handleExtension_at {g : ℕ} (s : LayeredSetting g)
    {w : List (SignedBand s.surface.carrier)} (hgood : s.IsGoodWord w) {p : s.surface.carrier}
    {V₁ : Set s.surface.carrier} (hV₁ : V₁ ∈ 𝓝 p)
    (hplow : ∀ i, p ∉ (s.low.curve i).range) (hphigh : ∀ i, p ∉ (s.high.curve i).range)
    (hpw : ∀ b ∈ w, p ∉ b.core.range) :
    ∃ (X : HandleExtension s w) (O : Set s.surface.carrier),
      p ∉ bentOutside X.plane X.radius ∧ IsOpen O ∧ (bentOutside X.plane X.radius)ᶜ ⊆ O ∧
      O ⊆ V₁ ∧ (∀ b ∈ X.moved, Disjoint (range b.band) O) ∧
      ((∀ b ∈ w, Disjoint (range b.band) V₁) → X.moved = w) := by
  have := s.connectedSpace
  obtain ⟨M, hM⟩ := SpatialFramedLink.exists_isSurgeryPresentation (s.collar.layeredLink w)
  have : ConnectedSpace M.carrier := hM.connectedSpace
  obtain ⟨N, hN⟩ := LayeredSetting.exists_splittingNode_isPresentedBy g s w M hgood hM
  obtain ⟨N', V₀, hgenus, hV₀, hmove⟩ := exists_stabilisedNode N
  obtain ⟨D, hD, hDV⟩ := hmove.exists_diffeomorph
  obtain ⟨hNg, -, hp⟩ := hN
  obtain ⟨C, hC, hCo, hdlow, hdhigh⟩ := hp.map_diffeomorph D hD
  have hst : IsStabilisationSet (D '' N.middle.lowSide) N'.middle.lowSide := hDV ▸ hV₀.image D
  have := N'.middle.connectedSpace
  obtain ⟨Bd⟩ := N'.middle.nonempty_saddleBands
  have hC' := N'.middle.isSideCollar
  have hC'o := N'.middle.preservesOrientation
  set S' := N'.middle.surface
  set U := D '' N.middle.lowSide
  set V := N'.middle.lowSide
  set C' : S'.carrier × ℝ → M.carrier := N'.middle.collar
  have v : CutVertex (g + 1) S'.carrier :=
    Bd.cutVertex (Finset.equivFinOfCardEq (hgenus.trans (congrArg (· + 1) hNg))).symm
  obtain ⟨π₀, e, h, B, a, b, H₀, hB, hV, haT, hbT, ⟨s₀, t₀, hst₀, hmeet, hind⟩, hdA, hdB⟩ :=
    hst.exists_bentOver hC
  -- the bend is moved off the curves and the narrowed word
  obtain ⟨gm, W, hgm, hγ, hW0, hW1, hWs, hWsign, hWcore, hWpos, hWrest, hpπ, O, hOopen, hπO, hOV,
      hWO⟩ :=
    exists_moved_plane_at H₀.isLocalDiffeomorph_plane H₀.injective_plane hB
      (Sum.elim s.low.curve s.high.curve) w hV₁ (fun i => i.casesOn hplow hphigh) hpw
  set π := gm ∘ π₀
  have hlow : ∀ i, (s.low.curve i).range ⊆ bentOutside π B := fun i => hγ (.inl i)
  have hhigh : ∀ i, (s.high.curve i).range ⊆ bentOutside π B := fun i => hγ (.inr i)
  have hgs : IsCompactlyIsotopicToId (𝓡 2) gm.symm := by
    obtain ⟨ψ, hψ, hl, -⟩ := hgm.isIsotopicToIdIn_univ.exists_inverse
    rw [show ⇑gm.symm = ψ from funext fun x => by
      conv_rhs => rw [← gm.apply_symm_apply x]
      exact (hl _).symm]
    exact hψ.isCompactlyIsotopicToId
  set C₁ : s.surface.carrier × ℝ → M.carrier := fun z => C (gm.symm z.1, z.2)
  have hC₁ : IsSideCollar C₁ U := hC.comp_isotopy gm.symm
  have H₁ : IsBentOver C₁ U V π e h B := H₀.comp_isotopy gm.symm
  have hC₁o : IsOrientationPreserving (s.surface.orientation.prod ManifoldOrientation.real)
      M.orientation C₁ :=
    IsOrientationPreserving.comp (g := C) (f := Prod.map gm.symm id) hCo
      (IsOrientationPreserving.prodMap hgs.isOrientationPreserving (isOrientationPreserving_id _)
        (gm.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (hC.isLocalDiffeomorph.mdifferentiable (by simp))
      ((gm.symm.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp))
  -- the surface of the stabilised side parametrises the bent level
  obtain ⟨k, hk, hki, hkd, hkr, hkin, hkout⟩ := H₁.exists_levelMap hC₁ hC'
  have K : IsLevelMap π h B k :=
    ⟨H₁.isLocalDiffeomorph_plane, H₁.injective_plane, H₁.isBentPlane, hk, hki, hkd, hkr⟩
  have hrel : ∀ p ∈ bentOutside π B, C' (outsideLift k p, 0) = C₁ (p, 0) := fun p hp => by
    have hkp := K.apply_lift hp
    by_cases hr : C' (outsideLift k p, 0) ∈ range e
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hkin _ z hz.symm).symm.trans hkp)
      rw [← hz, show z = (z.1, 0) from Prod.ext rfl h2, H₁.plane, show π z.1 = p from h1]
    · rw [(hkout _ hr).1, hkp]
  have hι := fun p hp => K.preservesOrientationAt_lift H₁ hC₁ hC' hC₁o hC'o hrel (p := p) hp
  -- the two curves of the bend
  have hfr : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → c.range ⊆ frontier V := fun hc x hx => by
    obtain ⟨z, hz, rfl⟩ := hc hx
    exact ((H₁.mem_frontier_iff hV hC₁.isOpen).2 z).2 hz.1
  obtain ⟨a', ha'⟩ := hC'.exists_curve a (hfr haT)
  obtain ⟨b', hb'⟩ := hC'.exists_curve b (hfr hbT)
  have hab : a'.MeetsOnce b' := hC'.meetsOnce ha' hb' hst₀ hmeet hind
  have hcurve : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier} {c' : SimpleClosedCurve (𝓡 2) S'.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → (∀ t, C' (c' t, 0) = c t) →
      (∀ q ∈ c'.range, (k q).1 ∉ bentOutside π B) ∧
        k '' c'.range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) ∧
        (∀ z ∈ e ⁻¹' c.range, planeLineSq z < B) ∧
        (fun q => C' (q, 0)) '' c'.range = e '' (e ⁻¹' c.range) := by
    intro c c' hc hc'
    have hz : ∀ t, ∃ z, e z = c t ∧ planeLineSq z < B ∧ k (c' t) = (π z.1, z.2) := fun t => by
      obtain ⟨z, hz, hzt⟩ := hc (mem_range_self t)
      exact ⟨z, hzt, hz.2, hkin _ z ((hc' t).trans hzt.symm)⟩
    refine ⟨?_, ?_, fun z hz' => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩ hO
      obtain ⟨z, -, hzB, hkz⟩ := hz t
      refine hO ⟨z.1, show ‖z.1‖ ^ 2 ≤ B + 2 from ?_, (congrArg Prod.fst hkz).symm⟩
      simp only [planeLineSq] at hzB
      nlinarith [sq_nonneg z.2]
    · ext y
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨z, hzt, -, hkz⟩ := hz t
        exact ⟨z, ⟨t, hzt.symm⟩, hkz.symm⟩
      · rintro ⟨z, ⟨t, ht⟩, rfl⟩
        exact ⟨c' t, mem_range_self t, hkin _ z ((hc' t).trans ht)⟩
    · obtain ⟨w, hw, hwz⟩ := hc hz'
      exact H₁.injective hwz ▸ hw.2
    · rw [image_preimage_eq_of_subset (hc.trans (image_subset_range _ _)), SimpleClosedCurve.range,
        SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext hc')
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := hcurve haT ha'
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hcurve hbT hb'
  have hba : b'.MeetsOnce a' :=
    ⟨fun u u' huu => Set.pair_comm (a'.velocity u') (b'.velocity u) ▸ hab.1 u' u huu.symm,
      by rw [inter_comm]; exact hab.2⟩
  obtain ⟨x', hx0, hxs⟩ := K.exists_cutVertex hB S'.orientation v hlow ha₁ hb₁ hab
  obtain ⟨y', hy0, hys⟩ := K.exists_cutVertex hB S'.orientation v hhigh hb₁ ha₁ hba
  have hxr : ∀ i : Fin g, (x'.curve i.succ).range = outsideLift k '' (s.low.curve i).range :=
    fun i => (congrArg Set.range (hxs i)).trans (range_comp _ _)
  have hyr : ∀ i : Fin g, (y'.curve i.succ).range = outsideLift k '' (s.high.curve i).range :=
    fun i => (congrArg Set.range (hys i)).trans (range_comp _ _)
  -- the setting in space
  set E : PlaneLine → EuclideanSpace ℝ (Fin 3) := fun z => s.collar.toFun (π z.1, z.2)
  obtain ⟨HS, J, hJ, hside, hJ0, hJout⟩ := s.isSideCollar.exists_layerCollar
    K.isLocalDiffeomorph_plane K.injective_plane K.isBentPlane hk hki hkd hkr
  let c' : LayerCollar S'.carrier :=
    ⟨s.collar.toFun ∘ J, hside.isLocalDiffeomorph, hside.injective⟩
  have hagree : ∀ p ∈ bentOutside π B, ∀ t,
      c'.toFun (outsideLift k p, t) = s.collar.toFun (p, t) := fun p hp t => by
    show s.collar.toFun (J (outsideLift k p, t)) = _
    rw [hJout _ (by rw [K.apply_lift hp]; exact hp), K.apply_lift hp]
  have hnew : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier} {q : SimpleClosedCurve (𝓡 2) S'.carrier},
      k '' q.range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) →
      (fun q => c'.toFun (q, 0)) '' q.range = E '' (e ⁻¹' c.range) := fun {c q} hq => by
    rw [show (fun q => c'.toFun (q, 0)) = s.collar.toFun ∘ k from
      funext fun q => congrArg s.collar.toFun (hJ0 q), image_comp, hq, image_image]
  have hspace : ∀ {x : CutVertex g s.surface.carrier} {z : CutVertex (g + 1) S'.carrier}
      {c : SimpleClosedCurve (𝓡 3) M.carrier},
      (∀ i, (x.curve i).range ⊆ bentOutside π B) →
      k '' (z.curve 0).range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) →
      (∀ i : Fin g, (z.curve i.succ).range = outsideLift k '' (x.curve i).range) →
      (Fin.cons (E '' (e ⁻¹' c.range)) fun i => (fun p => s.collar.toFun (p, 0)) ''
        (x.curve i).range) =
        fun i => (fun q => c'.toFun (q, 0)) '' (z.curve i).range := fun {x z c} hx h0 hs =>
          funext fun i => by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, hnew h0]
    | succ i => rw [Fin.cons_succ, hs,
        image_levelLift_eq (c := s.collar.toFun) (fun p hp => hagree p hp 0) (hx i)]
  have hne : ∃ p, p ∈ bentOutside π B := by
    obtain ⟨-, p, hp, -⟩ := K.isPreconnected_compl_lift hB isClosed_empty (empty_subset _)
      (by rw [compl_empty]; exact isPreconnected_univ)
    exact ⟨p, hp⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let s' : LayeredSetting (g + 1) :=
    { surface := S'
      connectedSpace := inferInstance
      collar := c'
      preservesOrientation := IsOrientationPreserving.comp (g := s.collar.toFun) (f := J)
        s.preservesOrientation (K.isOrientationPreserving_collar hι hJ hJout hp₀)
        (s.collar.isLocalDiffeomorph.mdifferentiable (by simp)) (hJ.mdifferentiable (by simp))
      lowSide := bentSide s.lowSide E h B
      isSideCollar := hside
      low := x'
      high := y'
      boundDisjointDiscsIn_low := by
        rw [← hspace (x := s.low) (c := a) hlow (by rw [hx0]; exact ha₂) hxr]
        exact (HS.boundDisjointDiscsIn_cons s.isSideCollar hlow ha₃).1 s.boundDisjointDiscsIn_low
          hdA
      boundDisjointDiscsIn_high := by
        rw [← hspace (x := s.high) (c := b) hhigh (by rw [hy0]; exact hb₂) hyr]
        exact (HS.boundDisjointDiscsIn_cons s.isSideCollar hhigh hb₃).2 s.boundDisjointDiscsIn_high
          hdB
      meetsOnce := fun i => by
        cases i using Fin.cases with
        | zero => rw [hx0, hy0]; exact hab
        | succ i => exact K.meetsOnce (hlow i) (hhigh i) (hxs i) (hys i) (s.meetsOnce i)
      disjoint := fun i j hij => by
        have hmiss : ∀ {q : SimpleClosedCurve (𝓡 2) S'.carrier} {S : Set s.surface.carrier},
            (∀ y ∈ q.range, (k y).1 ∉ bentOutside π B) → S ⊆ bentOutside π B →
            Disjoint q.range (outsideLift k '' S) := fun hq hS => disjoint_left.2 <| by
          rintro _ hy ⟨y, hyS, rfl⟩
          exact hq _ hy (by rw [K.apply_lift (hS hyS)]; exact hS hyS)
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact absurd rfl hij
        · rw [hx0, hyr]; exact hmiss ha₁ (hhigh _)
        · rw [hy0, hxr]; exact (hmiss hb₁ (hlow _)).symm
        · rw [hxr, hyr]
          exact (s.disjoint _ _ fun e' => hij (congrArg Fin.succ e')).image K.injOn_lift (hlow _)
            (hhigh _) }
  -- the word
  set w₁ := W.map (· 1) with hw₁
  have hw₁O : ∀ b ∈ w₁, range b.band ⊆ bentOutside π B := by
    simp only [hw₁, List.forall_mem_map]
    exact hW1
  have hw₁good : s.IsGoodWord w₁ := by
    simp only [LayeredSetting.IsGoodWord, hw₁, List.forall_mem_map]
    intro A hA
    obtain ⟨hpos, hconn⟩ := hgood _ (hW0 ▸ List.mem_map.2 ⟨A, hA, rfl⟩)
    refine ⟨hWpos A hA _ hpos 1, ?_⟩
    rwa [show (A 1).core.range = (A 0).core.range from congrArg Set.range (funext (hWcore A hA 1))]
  obtain ⟨w', hw'⟩ := K.exists_word w₁ hw₁O
  obtain ⟨hh, hhi, hT⟩ := TwistWord.exists_isotopy_of_families W hWs hWsign
  rw [hW0, ← hw₁] at hT
  have hzero : ∀ {c : SimpleClosedCurve (𝓡 2) S'.carrier},
      (∀ q ∈ c.range, (k q).1 ∉ bentOutside π B) →
      Disjoint c.range (outsideLift k '' bentOutside π B) := fun hc => disjoint_left.2 <| by
    rintro _ hq ⟨p, hp, rfl⟩
    exact hc _ hq (by rw [K.apply_lift hp]; exact hp)
  refine ⟨{
    plane := π
    isLocalDiffeomorph_plane := K.isLocalDiffeomorph_plane
    injective_plane := K.injective_plane
    radius := B
    radius_pos := hB
    setting := s'
    lift := outsideLift k
    injOn_lift := K.injOn_lift
    isLocalDiffeomorphAt_lift := fun p hp => K.isLocalDiffeomorphAt_lift hp
    preservesOrientationAt_lift := hι
    collar_lift := hagree
    low_subset := hlow
    high_subset := hhigh
    low_succ := fun i t => congrFun (hxs i) t
    high_succ := fun i t => congrFun (hys i) t
    low_zero := by show Disjoint (x'.curve 0).range _; rw [hx0]; exact hzero ha₁
    high_zero := by show Disjoint (y'.curve 0).range _; rw [hy0]; exact hzero hb₁
    moved := w₁
    moved_cores := by
      rw [hw₁, ← hW0, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun A hA => ⟨fun x => hWcore A hA 1 x, hWsign A hA 1⟩
    isGoodWord_moved := hw₁good
    moved_subset := hw₁O
    moved_isotopic := ⟨hh, hhi, hT⟩
    word := w'
    isPushedWord := hw'
    isGoodWord := fun b' hb' => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb'
      have hn₁ : n < w₁.length := hw'.length_eq ▸ hn
      obtain ⟨hband, -⟩ := List.Forall₂.get hw' hn₁ hn
      obtain ⟨hpos, hconn⟩ := hw₁good _ (List.getElem_mem hn₁)
      have hO := hw₁O _ (List.getElem_mem hn₁)
      refine ⟨isPositive_levelLift K hι hO hpos hband, ?_⟩
      rw [show (w'[n]).core.range = outsideLift k '' (w₁[n]).core.range by
        rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
        exact congrArg Set.range (funext fun t => congrFun hband (t, 0))]
      refine (K.isPreconnected_compl_lift hB ?_ ?_ hconn).1
      · rw [SimpleClosedCurve.range, ← (w₁[n]).core.periodic.image_Icc one_pos 0]
        exact (isCompact_Icc.image (w₁[n]).core.contMDiff_toFun.continuous).isClosed
      · rintro _ ⟨t, rfl⟩
        exact hO (mem_range_self _) }, O, hpπ, hOopen, hπO, hOV,
    by simpa only [hw₁, List.forall_mem_map] using hWO, fun hU => ?_⟩
  show W.map (· 1) = w
  rw [← hW0]
  exact List.map_congr_left fun A hA => hWrest A hA (hU _ (hW0 ▸ List.mem_map.2 ⟨A, hA, rfl⟩))

end ConjectureProofs.Semiclassical

end
