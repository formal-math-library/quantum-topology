/-
A manifold filled from the product of a punctured surface and the circle.
-/
import Canon.Bridge.Proofs.Export.Surgery.SeifertFilling
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.PresentationExists

/-!
# The standard link presents a Seifert filling

## Main results

* `Export.SeifertFillingData.exists_seifertModel_isPresentedBy`: a Seifert filling is presented
  by a model link of chains of its slopes.
-/

noncomputable section

open Set Metric Topology Sum Filter Canon
open scoped Manifold ContDiff

namespace Export.SeifertFillingData

variable {M : ClosedOrientedManifold 3} (D : SeifertFillingData M)

open Link.IsOpenTubeFamily in
/-- The model link presents the decomposed manifold. -/
theorem isPresentedBy_of_modelTubes {cs : List (List ℤ)} (hlen : cs.length = D.count)
    (hcol : ∀ i : Fin D.count,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i))
    {y : Fin (cs.length + 1 + D.genus) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ) {R r : ℝ}
    {hr : 0 < r} {hr' : r ≤ 1 / 10} {d : ℂ → Torus}
    {jP : tubeExterior (SeifertHandle.closedHandleTube hr hr') →
      Circle × ((d '' ball 0 1)ᶜ : Set Torus)}
    {hP : Fin 2 → SolidTorus → Circle × ((d '' ball 0 1)ᶜ : Set Torus)}
    (hg : IsDehnFillingBy (SeifertHandle.isTubeFamily_handleTube hr hr').boundaryTorus
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) jP hP)
    (hbd : ∀ t : Torus, ∃ hm : SolidTorus.boundaryMap t ∈
        tubeExterior (SeifertHandle.closedHandleTube hr hr'),
      (jP ⟨_, hm⟩).1 = t.1 ∧ ((jP ⟨_, hm⟩).2 : Torus) = d t.2)
    {L L' : SpatialFramedLink} (hiso : L.IsIsotopicUnoriented L')
    {τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {π : SeifertPiece cs D.genus ≃ Fin L'.numComponents}
    (hτ : IsModelTubes y ρ R hr hr' L' τ π)
    {e : OnePoint ℂ → (StandardCollar.surface D.genus).carrier}
    {f : Fin D.genus → Torus → (StandardCollar.surface D.genus).carrier}
    (base : IsBaseGluing (Sum.elim
      (fun i => y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc))
      fun k => y (Fin.natAdd (cs.length + 1) k)) ρ d D.chart e f)
    {c : ℂ → (StandardCollar.surface D.genus).carrier} (hc : IsPositiveDiscChart _ c)
    (hc0 : ∀ i, D.chart i 0 ∉ range c)
    (hspare : ∀ x ∈ closedBall (0 : ℂ) 1,
      e ↑(y (Fin.castAdd D.genus (Fin.last cs.length)) + ρ * x) = c x) :
    M.IsPresentedBy L := by
  obtain ⟨N, ψ, σ, g⟩ := hτ.hasTubeFramings.1.exists_isSurgeryGluing
  refine ⟨N, ⟨L', hiso, τ, ψ, σ, hτ.hasTubeFramings, g⟩, ?_⟩
  set y' : Fin D.count ⊕ Fin D.genus → ℂ := Sum.elim
    (fun i => y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc))
    (fun k => y (Fin.natAdd (cs.length + 1) k)) with hy'
  let idx : Fin D.count ⊕ Fin D.genus → Fin (cs.length + 1 + D.genus) :=
    Sum.elim (fun i => Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc)
      (fun k => Fin.natAdd (cs.length + 1) k)
  have hidx : ∀ b, y' b = y (idx b) := fun b => by rcases b with i | k <;> rfl
  have hne : ∀ b, idx b ≠ Fin.castAdd D.genus (Fin.last cs.length) := fun b e => by
    rcases b with i | k <;> simp [idx, Fin.ext_iff] at e <;> omega
  have hinj : Function.Injective idx := fun a b e => by
    rcases a with i | k <;> rcases b with i' | k' <;> simp [idx, Fin.ext_iff] at e ⊢ <;> omega
  let blk : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin D.genus × Fin 2 →
      Fin D.count ⊕ Fin D.genus := Sum.map (fun x => Fin.cast hlen x.1) Prod.fst
  let block : {x // x ≠ π (inl ())} → Fin D.count ⊕ Fin D.genus := fun x =>
    blk ((π.symm x.1).getRight (by
      rcases hx : π.symm x.1 with u | z
      · exact absurd (by rw [← π.apply_symm_apply x.1, hx]) x.2
      · rfl))
  have hblock : ∀ z hz, block ⟨π (inr z), hz⟩ = blk z := fun z hz => by simp [block]
  have hpiece : ∀ x : {x // x ≠ π (inl ())}, ∃ z hz, x = ⟨π (inr z), hz⟩ := fun x => by
    rcases hx : π.symm x.1 with u | z
    · exact absurd (by rw [← π.apply_symm_apply x.1, hx]) x.2
    · have e : x.1 = π (inr z) := by rw [← hx, π.apply_symm_apply]
      exact ⟨z, e ▸ x.2, Subtype.ext e⟩
  have hT : ∀ (z : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin D.genus × Fin 2) p,
      ∃ q ∈ SolidTorus.openPart, closedTube τ (π (inr z)) p = blockPoint (y' (blk z)) ρ q := by
    rintro (⟨i, k⟩ | x) p
    · refine ⟨chainTubes (cs.get i) k p, chainTubes_mem_openPart _ _ _, ?_⟩
      rw [hτ.chain ⟨i, k⟩ p, hy.toSphereThree_blockTube]
      simp [blk, hy']
    · refine ⟨_, SeifertHandle.closedHandleTube_mem_openPart hr hr' x.2 p, ?_⟩
      rw [hτ.handle x p, hy.toSphereThree_blockTube]
      rfl
  have H : IsBlockTubes y' ρ R (closedTube τ) (π (inl ())) block := by
    refine ⟨hy.pos, hτ.pos, hτ.lt_one, fun a b hab => ?_, fun a => ?_,
      g.tubes.isTubeFamily_closedTube, hτ.firstCoord_centre, hτ.secondCoord_centre, ?_⟩
    · show Disjoint (closedBall (y' a) ρ) (closedBall (y' b) ρ)
      rw [hidx, hidx]
      exact (hy.disjoint (hinj.ne hab)).mono (closedBall_subset_closedBall (by linarith [hy.pos]))
        (closedBall_subset_closedBall (by linarith [hy.pos]))
    · rw [hidx]
      exact (closedBall_subset_closedBall (by linarith [hy.pos])).trans (hτ.subset_ball _)
    · intro x p
      obtain ⟨z, hz, rfl⟩ := hpiece x
      obtain ⟨q, hq, e⟩ := hT z p
      exact ⟨q, hq, by rw [hblock]; exact e⟩
  have hc2 : ∀ b, closedBall (y' b) (2 * ρ) ⊆ ball 0 1 := fun b => hidx b ▸ hy.subset_ball _
  have hf := g.isDehnFillingBy
  have hglue : ∀ t : Torus, ψ (H.family.boundaryTorus (π (inl ())) (t.2, t.1) : SphereThree) =
      Link.onSolidTorus (σ (π (inl ()))) (t.1, (t.2 : ℂ)) := fun t => by
    have e := g.onSolidTorus_eq (π (inl ())) t.1 t.2 one_pos
    simp only [Complex.ofReal_one, one_mul] at e
    exact e.symm
  -- the fillings of the chains
  have hcoe : ∀ i : Fin D.count, Slope.ofCoprime (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0)
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0) (isCoprime_chainMatrix _) =
      Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i) := fun i =>
    (Slope.ofCoprime_eq_iff _ _).2 (hcol i)
  choose j₀ h₀ A hA hslope hAin hAbd using fun i : Fin D.count =>
    fillsToSlope_chainTubes (cs.get (Fin.cast hlen.symm i))
  have hchainF : ∀ i, ∃ F : SolidTorus → N.carrier, IsBlockFilling y' ρ block
      (fun q : tubeExterior (closedTube τ) => ψ q)
      (fun k p => Link.onSolidTorus (σ k) (p.1, p.2)) (inl i)
      (SolidTorus.boundaryMap ∘ (A i).symm) F := fun i => by
    refine H.exists_isBlockFilling hf (hc2 _)
      (em := ⟨fun k => π (inr (inl ⟨Fin.cast hlen.symm i, k⟩)), fun k k' e => by simpa using e⟩)
      (fun k => ⟨π.injective.ne inr_ne_inl, (hblock _ _).trans (by simp [blk])⟩) (fun x hx => ?_)
      (hχ := isTubeFamily_chainTubes _) (fun k => funext fun p => ?_) (hA i) fun t => ?_
    · obtain ⟨z, hz, rfl⟩ := hpiece x
      rw [hblock] at hx
      rcases z with ⟨i', k⟩ | x'
      · simp only [blk, Sum.map_inl, Sum.inl.injEq] at hx
        obtain rfl : i' = Fin.cast hlen.symm i := by rw [← hx]; simp
        exact ⟨k, rfl⟩
      · simp [blk] at hx
    · show closedTube τ (π (inr (inl ⟨Fin.cast hlen.symm i, k⟩))) p = _
      rw [hτ.chain _ p, hy.toSphereThree_blockTube]
      rfl
    · have hm : SolidTorus.boundaryMap t ∈
          tubeExterior (chainTubes (cs.get (Fin.cast hlen.symm i))) :=
        fun hm => by
          obtain ⟨k, p, -, e⟩ := mem_iUnion.1 hm
          exact SolidTorus.boundaryMap_notMem_openPart t (e ▸ hAin i k ⟨p, rfl⟩)
      exact ⟨hm, hAbd i _ ⟨_, hm⟩ (congrArg SolidTorus.boundaryMap ((A i).apply_symm_apply t).symm)⟩
  choose Fc hFc using hchainF
  -- the fillings of the handles
  have hφd : ∀ t : Torus, d t.2 ∈ (d '' ball 0 1)ᶜ := fun t => by
    obtain ⟨hm, -, e⟩ := hbd t
    exact e ▸ (jP ⟨_, hm⟩).2.2
  have hhandleF : ∀ k, ∃ F : Circle × ((d '' ball 0 1)ᶜ : Set Torus) → N.carrier,
      IsBlockFilling y' ρ block (fun q : tubeExterior (closedTube τ) => ψ q)
        (fun k p => Link.onSolidTorus (σ k) (p.1, p.2)) (inr k)
        (fun t => (t.1, ⟨d t.2, hφd t⟩)) F := fun k => by
    refine H.exists_isBlockFilling hf (hc2 _)
      (em := ⟨fun a => π (inr (inr (k, a))), fun a a' e => by simpa using e⟩)
      (fun a => ⟨π.injective.ne inr_ne_inl, hblock _ _⟩) (fun x hx => ?_)
      (hχ := SeifertHandle.isTubeFamily_handleTube hr hr') (fun a => funext fun p => ?_) hg
      fun t => ?_
    · obtain ⟨z, hz, rfl⟩ := hpiece x
      rw [hblock] at hx
      rcases z with x' | ⟨k', a⟩
      · simp [blk] at hx
      · simp only [blk, Sum.map_inr, Sum.inr.injEq] at hx
        subst hx
        exact ⟨a, rfl⟩
    · show closedTube τ (π (inr (inr (k, a)))) p = _
      rw [hτ.handle _ p, hy.toSphereThree_blockTube]
      rfl
    · obtain ⟨hm, e1, e2⟩ := hbd t
      exact ⟨hm, Prod.ext e1 (Subtype.ext e2)⟩
  choose Fh hFh using hhandleF
  have hO : IsCompact ((d '' ball 0 1)ᶜ : Set Torus) := by
    have := isCompact_iff_compactSpace.1
      (SeifertHandle.isTubeFamily_handleTube hr hr').isClosed_tubeExterior.isCompact
    have := hg.compactSpace_of_compactSpace
    have := (isCompact_univ (X := Circle × ((d '' ball 0 1)ᶜ : Set Torus))).image continuous_snd
    rw [image_univ, Prod.range_snd] at this
    exact isCompact_iff_isCompact_univ.2 this
  obtain ⟨Φ, hΦ⟩ := D.exists_homeomorph_filling H hf hglue hO base
    (fun i => hcoe i ▸ hslope i) hFc (φd := fun t => (t.1, ⟨d t.2, hφd t⟩))
    (fun t => ⟨rfl, rfl⟩) hFh
  refine ⟨Φ, ?_⟩
  -- near the centre of the spare disc
  set y₀ : ℂ := y (Fin.castAdd D.genus (Fin.last cs.length)) with hy₀
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.pos.ne'
  have hP₀ : ∀ u ∈ closedBall y₀ ρ, (u : OnePoint ℂ) ∈ blocksComplement y' ρ := by
    intro u hu hm
    obtain ⟨b, v, hv, ev⟩ := mem_iUnion.1 hm
    obtain rfl := OnePoint.coe_injective ev
    rw [hidx b] at hv
    exact disjoint_left.1 (hy.disjoint (hne b))
      (closedBall_subset_closedBall (by linarith [hy.pos]) (ball_subset_closedBall hv))
      (closedBall_subset_closedBall (by linarith [hy.pos]) hu)
  have hR₀ : ∀ u ∈ closedBall y₀ ρ, ‖u‖ < R := fun u hu =>
    mem_ball_zero_iff.1 (hτ.subset_ball _ (closedBall_subset_closedBall (by linarith [hy.pos]) hu))
  have hdom : ∀ z, ∀ u ∈ closedBall y₀ ρ, ((z, u) : Circle × ℂ) ∈ chartDomain := fun z u hu => by
    have hu2 : u ∈ closedBall y₀ (2 * ρ) :=
      closedBall_subset_closedBall (by linarith [hy.pos]) hu
    exact ⟨fun e => hy.ne_zero _ ((show u = 0 from e) ▸ hu2),
      mem_ball_zero_iff.1 (hy.subset_ball _ hu2)⟩
  have hc' := hc.comp_affine y₀ hy.pos
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, y₀.re, y₀.im]
  have hv : solidTorusCoord v = (1, y₀) := by simp [v, solidTorusCoord]
  have hy₀m : y₀ ∈ closedBall y₀ ρ := mem_closedBall_self hy.pos.le
  refine D.isTopologicallyOrientationPreserving_of_exteriorChart g Φ hc'
    (fun i ⟨w, hw⟩ => hc0 i ⟨_, hw⟩) (v := v)
    (show solidTorusCoord v ∈ chartDomain from hv ▸ hdom 1 y₀ hy₀m) (fun hm => ?_) ?_
  · have hm' : exteriorPoint 1 y₀ ∈ L'.sphereImage := by
      rw [exteriorPoint_eq_exteriorChart (hdom 1 y₀ hy₀m), ← hv]
      exact ⟨_, hm, rfl⟩
    obtain ⟨i, a, ea⟩ := g.tubes.mem_sphereImage_iff.1 hm'
    exact H.exteriorPoint_mem (hR₀ _ hy₀m).le (hP₀ _ hy₀m) 1
      (mem_iUnion.2 ⟨i, SolidTorus.core a, by simp [SolidTorus.openPart, SolidTorus.core], ea⟩)
  · have hcont : Continuous fun w : EuclideanSpace ℝ (Fin 3) => (solidTorusCoord w).2 := by
      show Continuous fun w : EuclideanSpace ℝ (Fin 3) => (⟨w 1, w 2⟩ : ℂ)
      exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun w : EuclideanSpace ℝ (Fin 3) => ((w 1, w 2) : ℝ × ℝ))
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by rw [hv]; exact ball_mem_nhds y₀ hy.pos)] with w hw
    set u := (solidTorusCoord w).2
    set z := (solidTorusCoord w).1
    have hu : u ∈ closedBall y₀ ρ := ball_subset_closedBall hw
    have hm := H.exteriorPoint_mem (hR₀ u hu).le (hP₀ u hu) z
    have e := hΦ _ (hP₀ u hu) z
    rw [H.surgeredMap_of_lt (h := fun k p => Link.onSolidTorus (σ k) (p.1, p.2))
      (x := ((u : OnePoint ℂ), z)) (hR₀ u hu) rfl hm] at e
    have hu' : ‖(u - y₀) / (ρ : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.pos.le, div_le_one hy.pos]
      exact mem_closedBall_iff_norm.1 hu
    have hes := hspare _ (mem_closedBall_zero_iff.2 hu')
    rw [mul_div_cancel₀ _ hρ0, add_sub_cancel] at hes
    rw [← hes] 
    rw [← exteriorPoint_eq_exteriorChart (hdom z u hu)]
    exact e

/-- A framed link on the pieces of the model presents the decomposed manifold. -/
theorem isPresentedBy_of_pieces {cs : List (List ℤ)} (hlen : cs.length = D.count)
    (hcol : ∀ i : Fin D.count,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i))
    {y : Fin (cs.length + 1 + D.genus) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (L : SpatialFramedLink) (π : SeifertPiece cs D.genus ≃ Fin L.numComponents)
    (hπ : ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
      L.framingNumber (π x) = pieceFraming x)
    (F : SeifertHandle.Filling) {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : IsPositiveDiscChart _ c) (hc0 : ∀ i, D.chart i 0 ∉ range c)
    (hbase : ∀ {d : ℂ → Torus}, ContinuousOn d (closedBall 0 2) → InjOn d (closedBall 0 2) →
      ∃ (e : OnePoint ℂ → (StandardCollar.surface D.genus).carrier)
        (f : Fin D.genus → Torus → (StandardCollar.surface D.genus).carrier),
        IsBaseGluing (Sum.elim
          (fun i => y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc))
          fun k => y (Fin.natAdd (cs.length + 1) k)) ρ d D.chart e f ∧
        ∀ x ∈ closedBall (0 : ℂ) 1,
          e ↑(y (Fin.castAdd D.genus (Fin.last cs.length)) + ρ * x) = c x) :
    M.IsPresentedBy L := by
  obtain ⟨d, r, hr, hr', hr20, hd, hdi, jP, hP, hg, hbd⟩ := F.exists_handleFilling
  obtain ⟨R, L', τ, π', hiso, hτ⟩ := exists_modelTubes hy hr hr20 L π hπ
  obtain ⟨e, f, base, hspare⟩ := hbase hd hdi
  exact D.isPresentedBy_of_modelTubes hlen hcol hy hg hbd hiso hτ base hc hc0 hspare

/-- A link on the pieces of a placed model with the framings of the model presents the decomposed
manifold. -/
theorem isPresentedBy_of_placing {cs : List (List ℤ)} (hlen : cs.length = D.count)
    (hcol : ∀ i : Fin D.count,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i))
    {y : Fin (cs.length + 1 + D.genus) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (L : SpatialFramedLink) (π : SeifertPiece cs D.genus ≃ Fin L.numComponents)
    (hπ : ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
      L.framingNumber (π x) = pieceFraming x) :
    M.IsPresentedBy L := by
  obtain ⟨c, hc, hcd, hceq, hc0⟩ := D.exists_spareDisc
  have hm : (D.count + 1) + D.genus = cs.length + 1 + D.genus := by rw [hlen]
  refine D.isPresentedBy_of_pieces hlen hcol hy L π hπ SeifertHandle.filling (hc (Fin.last _)) hc0
    fun {d} hd hdi => ?_
  obtain ⟨e, f, hec, hei, hf, hrim, hdisc, hcov, hmeet, hdj⟩ :=
    exists_baseEmbedding (g := D.genus) (m := D.count + 1) (y ∘ Fin.cast hm) hy.pos
      (fun i j hij => (hy.disjoint (fun h => hij (Fin.cast_injective _ h))).mono
        (closedBall_subset_closedBall (by linarith [hy.pos]))
        (closedBall_subset_closedBall (by linarith [hy.pos]))) hd hdi hc hcd
  have e1 : ∀ k, (y ∘ Fin.cast hm) (Fin.natAdd (D.count + 1) k) =
      y (Fin.natAdd (cs.length + 1) k) := fun k =>
    congrArg y (Fin.ext (by simp [hlen]))
  have e2 : ∀ i : Fin D.count, (y ∘ Fin.cast hm) (Fin.castAdd D.genus i.castSucc) =
      y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc) := fun i =>
    congrArg y (Fin.ext (by simp))
  have e3 : (y ∘ Fin.cast hm) (Fin.castAdd D.genus (Fin.last D.count)) =
      y (Fin.castAdd D.genus (Fin.last cs.length)) :=
    congrArg y (Fin.ext (by simp [hlen]))
  simp only [e1] at hec hei hrim hcov hmeet
  exact ⟨e, f, ⟨hec, hei, fun k => (hf k).1, fun k => (hf k).2, hrim,
    fun i x hx => by rw [← hceq i x hx, ← hdisc _ x hx, e2]; rfl, hcov, hmeet, hdj⟩,
    fun x hx => e3 ▸ hdisc _ x hx⟩

/-- A Seifert decomposition has a model of chains of its numbers that presents it, with entries at
least two after the first and no suffix of numerator zero. -/
theorem exists_seifertModel_isPresentedBy :
    ∃ (cs : List (List ℤ)) (hlen : cs.length = D.count) (L : SpatialFramedLink)
      (e : Fin (seifertStrands cs D.genus) ≃ Fin L.numComponents),
      L.IsSeifertModel cs D.genus e ∧ M.IsPresentedBy L ∧
      (∀ i : Fin D.count,
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i)) ∧
      ∀ c ∈ cs, (∀ x ∈ c.tail, 2 ≤ x) ∧ ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0 := by
  choose ch hcol _ htail hsuf using fun i : Fin D.count =>
    exists_chainMatrix_col (Int.natCast_pos.2 (D.p_pos i)) (D.isCoprime i)
  obtain ⟨cs, rfl⟩ : ∃ cs, cs = List.ofFn ch := ⟨_, rfl⟩
  have hlen : (List.ofFn ch).length = D.count := List.length_ofFn
  have hcol' : ∀ i : Fin D.count,
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = -D.q i) := fun i => by
    simpa using hcol i
  obtain ⟨y, ρ, hy, L, e, hL, π, hπ⟩ :=
    exists_isSeifertModel_pieces (List.ofFn ch) D.genus
  refine ⟨_, hlen, L, e, hL, D.isPresentedBy_of_placing hlen hcol' hy L π hπ, hcol', fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact ⟨htail i, hsuf i⟩

end Export.SeifertFillingData

end
