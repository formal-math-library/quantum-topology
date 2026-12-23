/-
Surgery on a meridian link gives the double of the handlebody.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.CollarShift
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DoubleSurgery
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.BallExistence

/-!
# Surgery on a meridian link is the double

Let `S³ = H ∪ H'` be a Heegaard splitting.  Surgery on the 3-sphere along a system of meridians of
`H` with the framing of the Heegaard surface gives the double of `H`.

The homeomorphism of the two manifolds keeps the points of `H` outside the collar of the Heegaard
surface.  It is followed by a shift that takes a layer of the collar to its mirror image in the
other copy of `H`, and then made smooth without a change on the two parts.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_isFramedSurgery_double`: the surgery.
* `ComparisonTheorems.SkeinHermitianForm.linkingMatrix_eq_zero_and_exists_isFramedSurgery`: what it does
  to links in `H`.
-/

open Set Metric Function Filter Topology WRT Knot
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The map of a surgery is a local diffeomorphism off the link. -/
theorem isLocalDiffeomorphAt_of_isFramedSurgery {M N ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N} (h : Clasper.IsFramedSurgery o κ oN f ν)
    {x : M} (hx : x ∉ Clasper.GraphClasper.tubeCores κ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := by
  have hC : IsClosed (Clasper.GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (by
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      exact h.2.1.contMDiffAt (hC.isOpen_compl.mem_nhds hy))
    (Manifold.Orientation.PreservesAt.bijective_mfderiv (h.2.2.2.1 x hx))

/-- A surgery followed by a diffeomorphism that keeps the orientations is a surgery. -/
theorem isFramedSurgery_diffeomorph_comp {M N P ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {oP : Manifold.Orientation (𝓡 3) P} {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}
    (h : Clasper.IsFramedSurgery o κ oN f ν) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ P) (hΦ : oN.Preserves oP Φ) :
    Clasper.IsFramedSurgery o κ oP (Φ ∘ f) fun i => Φ ∘ ν i := by
  have hΦd := Φ.contMDiff.mdifferentiable (by simp)
  have hU := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  obtain ⟨hκ, hfs, hfi, hfo, hνs, hνo, hνi, hνc, hcov, hglue⟩ := h
  refine ⟨hκ, Φ.contMDiff.comp_contMDiffOn hfs, Φ.injective.comp_injOn hfi, fun p hp =>
    (hΦ _).comp (hfo p hp) (hΦd _) ((hfs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)),
    fun i => Φ.contMDiff.comp_contMDiffOn (hνs i), fun i q hq => (hΦ _).comp (hνo i q hq) (hΦd _)
      (((hνs i).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hq)).mdifferentiableAt
        (by simp)),
    fun i j q hq q' hq' => Φ.injective.eq_iff.trans (hνi i j q hq q' hq'), fun i s hs => ?_, ?_,
    fun i t φ r hr => congrArg Φ (hglue i t φ r hr)⟩
  · rw [image_comp] at hs
    exact hνc i s (Φ.injective.mem_set_image.1 hs)
  · simp_rw [image_comp]
    rw [← image_iUnion, ← image_union, hcov, image_univ]
    exact Φ.surjective.range_eq

/-- The heights of the collar: they increase from `-1` to `0`, and the point with the opposite
parameter has the height of the mirror image in the middle. -/
theorem height_spec : StrictMono (fun t : ℝ => -1 / (1 + Real.exp t)) ∧
    (∀ t : ℝ, -1 / (1 + Real.exp t) ∈ Ioo (-1 : ℝ) 0) ∧
    (∀ t : ℝ, -1 - -1 / (1 + Real.exp (-t)) = -1 / (1 + Real.exp t)) ∧
    ∀ k ∈ Ioo (-1 : ℝ) 0, ∃ t : ℝ, -1 / (1 + Real.exp t) = k := by
  refine ⟨fun s t hst => ?_, fun t => ⟨?_, ?_⟩, fun t => ?_,
    fun k hk => ⟨Real.log (-1 / k - 1), ?_⟩⟩
  · have := Real.exp_pos s
    simp only [neg_div]
    gcongr
  · rw [neg_div, neg_lt_neg_iff, div_lt_one (by positivity)]
    linarith [Real.exp_pos t]
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · have := Real.exp_pos t
    rw [Real.exp_neg]
    field_simp
    ring
  · have h1 : 1 < -1 / k := by
      rw [lt_div_iff_of_neg hk.2]
      linarith [hk.1]
    have h2 := hk.2.ne
    rw [Real.exp_log (by linarith)]
    field_simp
    ring

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}

/-- **Surgery on a meridian link gives the double.**  The bands of the link lie on the Heegaard
surface.  Off the collar the map of the surgery is the first inclusion, and it takes the mirror
image of a compact set in the collar to the copy of this set in the second handlebody. -/
theorem exists_isFramedSurgery_double {c : F × ℝ → s.lower}
    (hc : ∀ x t, (c (x, t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (x, -1 / (1 + Real.exp t)))
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (hL : IsMeridianLink s L) (hN : IsHandlebodyDouble s N i₁ i₂) {B : Set (F × ℝ)}
    (hB : IsCompact B) :
    ∃ (T : Tube L.toLink) (φ : _ → N.carrier) (ν : Fin g → ℝ × ℂ → N.carrier),
      L.IsFramedBy T ∧
      Clasper.IsFramedSurgery s.orientation (fun i => T i) N.orientation φ ν ∧
      (∀ p : s.lower, p ∉ range c → φ p = i₁ p) ∧
      (∀ x t, (x, t) ∈ B → φ (c (x, -t)) = i₂ (c (x, t))) ∧
      (∀ i (t r : ℝ), T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0)) ∧
      Disjoint T.closedTube
        (Subtype.val '' ((range c)ᶜ ∪ c '' (Prod.map id Neg.neg '' B))) := by
  obtain ⟨hmono, hmem, hmirror, hheight⟩ := height_spec
  -- the heights of the mirror image
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ p ∈ B, |p.2| ≤ m := by
    obtain ⟨m, hm⟩ := hB.exists_bound_of_continuousOn continuous_snd.continuousOn
    exact ⟨|m|, abs_nonneg m, fun p hp => (hm p hp).trans (le_abs_self m)⟩
  obtain ⟨a, ha⟩ : ∃ a, a = -1 / (1 + Real.exp (-(m + 1))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -1 / (1 + Real.exp (m + 1)) := ⟨_, rfl⟩
  have ha1 : -1 < a := ha ▸ (hmem _).1
  have hb0 : b < 0 := hb ▸ (hmem _).2
  have hBab : ∀ x t, (x, t) ∈ B → -1 / (1 + Real.exp (-t)) ∈ Ioo a b := fun x t hxt => by
    have h1 := abs_le.1 (hm _ hxt)
    rw [ha, hb]
    exact ⟨hmono (by linarith [h1.2]), hmono (by linarith [h1.1])⟩
  have hab : a < b := ha ▸ hb ▸ hmono (by linarith)
  obtain ⟨a', ha', haa'⟩ := exists_between ha1
  obtain ⟨a'', ha'', haa''⟩ := exists_between ha'
  -- the shift and the surgery
  obtain ⟨Ξ, hΞ, hΞ'⟩ := hN.exists_collarShift haa' hb0
  have hbi : IsOpenMap s.bicollar := s.isLocalDiffeomorph.isOpenMap
  have hbc : Continuous s.bicollar := s.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨T, M, f, ν, G, hTL, hTW, hTs, hS, hG⟩ := exists_homeomorph_double hL hN
    (hbi _ (isOpen_univ.prod (isOpen_Ioo (a := b) (b := 1))))
    (fun x => ⟨(x, 0), ⟨mem_univ _, hb0, one_pos⟩, rfl⟩)
  have hl : ∀ x k, s.bicollar (x, k) ∈ s.lower ↔ k < 0 := s.isSplittingCollar.mem_left_iff
  have hu : ∀ p ∈ s.lower, p ∉ s.upper := fun p hp hp' =>
    s.isSplittingCollar.disjoint.le_bot ⟨hp, hp'⟩
  have hW : ∀ q, q ∉ s.bicollar '' (univ ×ˢ Ioo b 1) → q ∈ halfExterior T := fun q hq hq' => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hq'
    exact hq (hTW i p)
  have hcore : ∀ q ∈ halfExterior T, q ∉ Clasper.GraphClasper.tubeCores fun i => T i :=
    halfExterior_subset T
  have : CompactSpace F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).1
  have hcl : ∀ u v : ℝ, IsClosed (s.bicollar '' (univ ×ˢ Icc u v)) := fun u v =>
    ((isCompact_univ.prod isCompact_Icc).image hbc).isClosed
  -- the part off the collar
  have hdeep : ∀ p ∈ s.lower, p ∉ s.bicollar '' (univ ×ˢ Icc a' 0) →
      p ∈ halfExterior T ∧ ∀ᶠ q in 𝓝 p, G.trans Ξ (f q) = i₁ q := by
    have key : ∀ p ∈ s.lower, p ∉ s.bicollar '' (univ ×ˢ Icc a' 0) → p ∈ halfExterior T := by
      intro p hp hp'
      refine hW p ?_
      rintro ⟨⟨x, k⟩, ⟨-, hk⟩, rfl⟩
      exact hp' ⟨(x, k), ⟨mem_univ _, (haa'.trans hab).le.trans hk.1.le, ((hl x k).1 hp).le⟩, rfl⟩
    refine fun p hp hp' => ⟨key p hp hp', ?_⟩
    filter_upwards [s.lower.isOpen.mem_nhds hp, (hcl a' 0).isOpen_compl.mem_nhds hp'] with q hq hq'
    show Ξ (G (f q)) = i₁ q
    rw [hG q (key q hq hq') (hu q hq)]
    exact hΞ' q (hu q hq) fun h => hq' (image_mono (prod_mono_right Ioc_subset_Icc_self) h)
  -- the part in the collar
  have hslab : ∀ x, ∀ k ∈ Ioo a b, s.bicollar (x, k) ∈ halfExterior T ∧
      ∀ᶠ q in 𝓝 (x, k), G.trans Ξ (f (s.bicollar q)) = i₂ (s.bicollar (q.1, -1 - q.2)) := by
    have key : ∀ x, ∀ k ∈ Ioo a b, s.bicollar (x, k) ∈ halfExterior T := by
      intro x k hk
      refine hW _ ?_
      rintro ⟨⟨y, l⟩, ⟨-, hl'⟩, he⟩
      exact (hk.2.trans hl'.1).ne (congrArg Prod.snd (s.injective he)).symm
    refine fun x k hk => ⟨key x k hk, ?_⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hk)]
      with q hq
    show Ξ (G (f (s.bicollar q))) = _
    rw [hG _ (key q.1 q.2 hq) (hu _ ((hl q.1 q.2).2 (hq.2.trans hb0)))]
    exact hΞ q.1 q.2 ⟨hq.1.le, hq.2.le⟩ (ha1.trans hq.1).le
  -- the closed set on which the homeomorphism is kept
  let C : Set _ := ((s.upper : Set _) ∪ s.bicollar '' (univ ×ˢ Ioo a'' 1))ᶜ
  have hC : IsClosed C :=
    (s.upper.isOpen.union (hbi _ (isOpen_univ.prod isOpen_Ioo))).isClosed_compl
  have hCl : ∀ p ∈ C, p ∈ s.lower ∧ p ∉ s.bicollar '' (univ ×ˢ Icc a' 0) := by
    refine fun p hp => ⟨by_contra fun h => ?_, fun ⟨q, hq, he⟩ => hp (.inr ⟨q,
      ⟨hq.1, haa''.trans_le hq.2.1, hq.2.2.trans_lt one_pos⟩, he⟩)⟩
    obtain ⟨⟨x, k⟩, ⟨-, hk⟩, rfl⟩ := s.image_zero.superset
      (show p ∈ ((s.lower : Set _) ∪ s.upper)ᶜ from fun h' => h'.elim h fun h' => hp (.inl h'))
    obtain rfl : k = 0 := hk
    exact hp (.inr ⟨(x, 0), ⟨mem_univ _, by linarith, one_pos⟩, rfl⟩)
  let μ := fun p : F × ℝ => s.bicollar (p.1, -1 / (1 + Real.exp (-p.2)))
  have hμ : Continuous μ := by
    refine hbc.comp (continuous_fst.prodMk (continuous_const.div (by fun_prop) fun p => ?_))
    positivity
  have hK : IsCompact (C ∪ μ '' B) := hC.isCompact.union (hB.image hμ)
  have hKE : C ∪ μ '' B ⊆ halfExterior T := by
    rintro _ (hq | ⟨⟨x, t⟩, hxt, rfl⟩)
    · exact (hdeep _ (hCl _ hq).1 (hCl _ hq).2).1
    · exact (hslab x _ (hBab x t hxt)).1
  have hP : IsClosed (f '' (C ∪ μ '' B)) := (hK.image_of_continuousOn
    (hS.2.1.continuousOn.mono fun q hq => hcore q (hKE hq))).isClosed
  have hf : ∀ q ∈ halfExterior T, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q := fun q hq =>
    isLocalDiffeomorphAt_of_isFramedSurgery hS (hcore q hq)
  let r : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun k => -1 - k
      invFun := fun k => -1 - k
      left_inv := fun k => by ring
      right_inv := fun k => by ring
      contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff }
  obtain ⟨Φ, hΦ⟩ := BordismPresentation.exists_diffeomorph_eqOn_of_boundary (I := 𝓡 3) (by simp)
    (G.trans Ξ) (fun _ => iff_of_true BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint) hP
    (fun _ h => absurd BoundarylessManifold.isInteriorPoint h) (by
      rintro _ ⟨q, hq | ⟨⟨x, t⟩, hxt, rfl⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := hdeep q (hCl q hq).1 (hCl q hq).2
        exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hf q h1)
          (hN.preservesAt (hCl q hq).1).1.1 h2
      · obtain ⟨h1, h2⟩ := hslab x _ (hBab x t hxt)
        refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := f ∘ s.bicollar)
          (w := (x, -1 / (1 + Real.exp (-t))))
          ((s.isLocalDiffeomorph _).comp (𝓡 3) M.carrier (hf _ h1)) ?_ h2
        refine (((Diffeomorph.refl J F ∞).prodCongr r).isLocalDiffeomorph _).comp (𝓡 3) N.carrier
          ((s.isLocalDiffeomorph _).comp (𝓡 3) N.carrier
            (hN.preservesAt ((hl _ _).2 ?_)).2.1)
        show -1 - -1 / (1 + Real.exp (-t)) < 0
        rw [hmirror]
        exact (hmem t).2)
  have hΦC : ∀ p ∈ C, Φ (f p) = i₁ p := fun p hp =>
    (hΦ (mem_image_of_mem f (.inl hp))).trans (hdeep p (hCl p hp).1 (hCl p hp).2).2.self_of_nhds
  -- the orientation
  have : ConnectedSpace N.carrier := connectedSpace_iff_univ.2 hN.isConnected_univ
  have hM : ConnectedSpace M.carrier := G.symm.surjective.connectedSpace G.symm.continuous
  obtain ⟨x₀⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have hx₀ : s.bicollar (x₀, -2) ∈ s.lower := (hl _ _).2 (by norm_num)
  have hx₀C : ∀ᶠ q in 𝓝 (s.bicollar (x₀, -2)), q ∈ C := by
    have h1 : s.bicollar (x₀, -2) ∉ s.bicollar '' (univ ×ˢ Icc a'' 1) := by
      rintro ⟨⟨x, k⟩, ⟨-, hk⟩, he⟩
      have h2 : k = -2 := congrArg Prod.snd (s.injective he)
      linarith [hk.1]
    filter_upwards [s.lower.isOpen.mem_nhds hx₀, (hcl a'' 1).isOpen_compl.mem_nhds h1]
      with q hq hq'
    exact fun h => h.elim (hu q hq) fun h =>
      hq' (image_mono (prod_mono_right Ioo_subset_Icc_self) h)
  have hx₀E := hKE (.inl hx₀C.self_of_nhds)
  have hΦo : M.orientation.Preserves N.orientation Φ := fun y => by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => Φ.isLocalDiffeomorph y) (mem_univ _)
      ((hS.2.2.2.1 _ (hcore _ hx₀E)).of_comp_right
        ((hN.preservesAt hx₀).1.2.congr_of_eventuallyEq ?_)
        (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hf _ hx₀E).contMDiffAt.mdifferentiableAt (by simp))) (mem_univ y)
    filter_upwards [hx₀C] with q hq using (hΦC q hq).symm
  refine ⟨T, Φ ∘ f, _, hTL, isFramedSurgery_diffeomorph_comp hS Φ hΦo,
    fun p hp => ?_, fun x t hxt => ?_, hTs, disjoint_left.2 fun q hq hq' => ?_⟩
  · refine hΦC p ?_
    rintro (h | ⟨⟨x, k⟩, ⟨-, hk⟩, he⟩)
    · exact hu p p.2 h
    · obtain ⟨t, ht⟩ := hheight k ⟨ha''.trans hk.1, (hl x k).1 (he ▸ p.2)⟩
      exact hp ⟨(x, t), Subtype.ext (by rw [hc, ht, he])⟩
  · rw [hc, hc]
    refine (hΦ (mem_image_of_mem f (.inr (mem_image_of_mem μ hxt)))).trans ?_
    refine (hslab x _ (hBab x t hxt)).2.self_of_nhds.trans ?_
    rw [hmirror]
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨⟨x, k⟩, ⟨-, hk⟩, he⟩ := hTW i p
    rcases hq' with ⟨y, hy | ⟨_, ⟨⟨z, t⟩, hzt, rfl⟩, rfl⟩, hy'⟩
    · have hk0 : k < 0 := (hl x k).1 (he.trans hy'.symm ▸ y.2)
      obtain ⟨t, ht⟩ := hheight k ⟨ha1.trans (hab.trans hk.1), hk0⟩
      exact hy ⟨(x, t), Subtype.ext (by rw [hc, ht, he, hy'])⟩
    · have h1 := congrArg Prod.snd (s.injective (he.trans (hy'.symm.trans (hc z (-t)))))
      exact (hk.1.trans_eq h1).not_gt (hBab z t hzt).2

/-- **Links in the double by surgery on a meridian link.**  The linking matrix of the meridian link
is zero, and surgery on it carries a link off the collar together with the mirror image of a link in
the collar to the two links in the two copies of the handlebody. -/
theorem linkingMatrix_eq_zero_and_exists_isFramedSurgery {c : F × ℝ → s.lower}
    (hc : ∀ x t, (c (x, t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (x, -1 / (1 + Real.exp t)))
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g)
    (hL : IsMeridianLink s L) :
    L.toLink.linkingMatrix L.framing = 0 ∧
      ∀ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ →
        ∀ (L₁ : Skein.FramedLink (𝓡 3) s.lower) (L₂ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
          Disjoint (L₁ : Set s.lower) (range c) →
            ∃ (T : Tube L.toLink) (φ : _ → N.carrier) (ν : Fin g → ℝ × ℂ → N.carrier),
              L.IsFramedBy T ∧
              Clasper.IsFramedSurgery s.orientation (fun i => T i) N.orientation φ ν ∧
              φ '' (Subtype.val '' ((L₁ : Set s.lower) ∪
                  c '' (Prod.map id Neg.neg '' (L₂ : Set (F × ℝ))))) =
                i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
                  i₂ '' (Subtype.val '' (c '' (L₂ : Set (F × ℝ)))) := by
  refine ⟨hL.linkingMatrix_eq_zero, fun N i₁ i₂ hN L₁ L₂ hd => ?_⟩
  obtain ⟨T, φ, ν, hT, hS, h₁, h₂, -⟩ := exists_isFramedSurgery_double hc hL hN L₂.isCompact_coe
  refine ⟨T, φ, ν, hT, hS, ?_⟩
  rw [image_union, image_union]
  simp only [image_image]
  exact congrArg₂ _ (image_congr fun p hp => h₁ p (disjoint_left.1 hd hp))
    (image_congr fun p hp => h₂ p.1 p.2 hp)

end ComparisonTheorems.SkeinHermitianForm
