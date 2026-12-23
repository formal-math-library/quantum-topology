/-
The sheets of two models of walls carried to one another.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.BandCarry
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.DefectTQFT.RTDefect.Proofs.Value.SheetTrace
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClosedFamily
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndsStraighten
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothUpgrade
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# The sheets of two models of one system of walls

A homeomorphism relative to the ends that carries walls to walls, read through the motions of two
fillings, is straightened in the collars.  It then carries the middles of the sheets of the one
model onto those of the other, with the colours and the positive sides, and over the circles the
segments to the segments.

## Main definitions and results

* `FieldTheoryResults.RTDefect.transport e F F'`: the homeomorphism read through the two motions.
* `FieldTheoryResults.RTDefect.IsStraightMatch`, `FieldTheoryResults.RTDefect.exists_straightMatch`: the straightened
  homeomorphism and what it does to the sheets.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {V V' : BordismB S.surface S'.surface} {W : WallPattern θ V.carrier}
  {W' : WallPattern θ V'.carrier} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₒ : WallPattern θ S'.surface.carrier} {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ}

/-- Two middles of sheets homeomorphic by the restriction of a homeomorphism. -/
theorem exists_sheetHomeomorph {P : CircleModel θ S} {P' : CircleModel θ S'}
    (M : WallModel k P P' V) (M' : WallModel k P P' V') (g : V.carrier ≃ₜ V'.carrier)
    {i : Fin M.count} {j : Fin M'.count} (h : ∀ y, g y ∈ sheetMiddle M' j ↔ y ∈ sheetMiddle M i) :
    ∃ ψ : (M.sheet i).carrier ≃ₜ (M'.sheet j).carrier,
      ∀ x, g (M.band i (x, 0)) = M'.band j (ψ x, 0) := by
  have hi : IsEmbedding fun x => M.band i (x, (0 : ℝ)) :=
    (isOpenEmbedding_band M i).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hj : IsEmbedding fun x => M'.band j (x, (0 : ℝ)) :=
    (isOpenEmbedding_band M' j).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let ψ : (M.sheet i).carrier ≃ₜ (M'.sheet j).carrier :=
    hi.toHomeomorph.trans ((g.subtype fun y => (h y).symm).trans hj.toHomeomorph.symm)
  exact ⟨ψ, fun x => (congrArg Subtype.val
    (hj.toHomeomorph.apply_symm_apply ((g.subtype fun y => (h y).symm) (hi.toHomeomorph x)))).symm⟩

/-- A map into a sheet with the middle points of a rim is a local diffeomorphism with it. -/
theorem isLocalDiffeomorphAt_of_middle_eq {P : CircleModel θ S} {P' : CircleModel θ S'}
    (M : WallModel k P P' V) (c : Fin P.count ⊕ Fin P'.count) {j : Fin M.count}
    (hj : M.owner c = j) {f : EuclideanHalfSpace 1 × Circle → (M.sheet j).carrier}
    {q : EuclideanHalfSpace 1 × Circle}
    (h : ∀ᶠ q' in 𝓝 q, M.band j (f q', 0) = M.band (M.owner c) (M.rim c q', 0)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ f q := by
  subst hj
  exact (M.isLocalDiffeomorph_rim c q).congr_of_eventuallyEq
    (h.mono fun q' hq => congrArg Prod.fst ((isOpenEmbedding_band M _).injective hq))

variable (e : V.carrier ≃ₜ V'.carrier) (F : WallFilling k W a b) (F' : WallFilling k W' a b)

/-- A homeomorphism of bordisms read through the motions of two fillings. -/
def transport : V.carrier ≃ₜ V'.carrier :=
  F.motion.last.symm.trans (e.trans F'.motion.last)

variable {e F F'}

/-- A homeomorphism relative to the ends is read as one relative to the ends. -/
theorem transport_foot (hin : ∀ x, e (V.inEnd x) = V'.inEnd x)
    (hout : ∀ x, e (V.outEnd x) = V'.outEnd x) (v : (S.surface.sum S'.surface).carrier) :
    transport e F F' (V.doubleCollar (Manifold.halfLineMk 0, v)) =
      V'.doubleCollar (Manifold.halfLineMk 0, v) := by
  rcases v with x | x
  · obtain ⟨x, rfl⟩ := a.motion.last.surjective x
    change F'.motion.last (e (F.motion.last.symm (V.inEnd (a.motion.last x)))) = _
    rw [show F.motion.last.symm (V.inEnd (a.motion.last x)) = V.inEnd x from
        F.motion.last.symm_apply_eq.2 (F.motion_inEnd 1 x).symm, hin]
    exact F'.motion_inEnd 1 x
  · obtain ⟨x, rfl⟩ := b.motion.last.surjective x
    change F'.motion.last (e (F.motion.last.symm (V.outEnd (b.motion.last x)))) = _
    rw [show F.motion.last.symm (V.outEnd (b.motion.last x)) = V.outEnd x from
        F.motion.last.symm_apply_eq.2 (F.motion_outEnd 1 x).symm, hout]
    exact F'.motion_outEnd 1 x

/-- The walls are the middles, through the motion. -/
theorem symm_last_mem_support_iff (y : V.carrier) :
    F.motion.last.symm y ∈ W.support ↔ y ∈ ⋃ i, sheetMiddle F.model i := by
  refine Iff.trans ⟨fun h => ⟨_, h, F.motion.last.apply_symm_apply y⟩, ?_⟩
    (Set.ext_iff.1 F.image_support y)
  rintro ⟨z, hz, rfl⟩
  rwa [F.motion.last.symm_apply_apply]

variable (e F F') in
/-- The homeomorphism `g` carries the collars to the collars up to the depth `η / 2`, equals the
transport off the collars of depth `η`, and carries the middle of the sheet `i` to that of the
sheet `σ i` by `ψ i`, along the segments near the circles and with the positive sides. -/
structure IsStraightMatch (η : ℝ) (g : V.carrier ≃ₜ V'.carrier)
    (σ : Fin F.model.count ≃ Fin F'.model.count)
    (ψ : ∀ i, (F.model.sheet i).carrier ≃ₜ (F'.model.sheet (σ i)).carrier) : Prop where
  collar : ∀ p, Manifold.halfLineCoord p.1 ≤ η / 2 → g (V.doubleCollar p) = V'.doubleCollar p
  away : ∀ y, y ∉ V.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η} →
    transport e F F' y ∉ V'.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η} →
      g y = transport e F F' y
  middle : ∀ i x, g (F.model.band i (x, 0)) = F'.model.band (σ i) (ψ i x, 0)
  owner_eq : ∀ c, σ (F.model.owner c) = F'.model.owner c
  algebra_eq : ∀ i, F'.model.algebra (σ i) = F.model.algebra i
  product : ∀ c u, Manifold.halfLineCoord u ≤ η / 2 → ∀ z r,
    g (F.model.band (F.model.owner c) (F.model.rim c (u, z), r)) =
      F'.model.band (F'.model.owner c) (F'.model.rim c (u, z), r)
  agree : ∀ i x, F.model.band i (x, 0) ∈
      V.doubleCollar '' {p | Manifold.halfLineCoord p.1 < η / 2} →
    (∀ r, g (F.model.band i (x, r)) = F'.model.band (σ i) (ψ i x, r)) ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ i) x
  side : ∀ i x, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    g (F.model.band i (x, r)) ∈ F'.model.band (σ i) '' {q | 0 < q.2}

/-- **The straightened transport.**  A homeomorphism relative to the ends that carries tame
walls to one another gives a straight match of the sheets of any two fillings. -/
theorem exists_straightMatch (hin : ∀ x, e (V.inEnd x) = V'.inEnd x)
    (hout : ∀ x, e (V.outEnd x) = V'.outEnd x)
    (hW' : W'.IsTameOn 3 ((𝓡∂ (2 + 1)).interior V'.carrier)) (hcar : W.IsCarried e W') :
    ∃ η > (0 : ℝ), ∃ g σ ψ, IsStraightMatch e F F' η g σ ψ := by
  set g₀ := transport e F F' with hg₀
  obtain ⟨η₁, hη₁, hprod, htrace⟩ := exists_trace F.model
  obtain ⟨η₂, hη₂, hprod', htrace'⟩ := exists_trace F'.model
  set η := min η₁ η₂ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₂
  have hfoot := transport_foot (e := e) (F := F) (F' := F') hin hout
  obtain ⟨g, hgc, hgaway, hgset⟩ := exists_straighten V.isOpenEmbedding_doubleCollar
    V'.isOpenEmbedding_doubleCollar g₀ hfoot hη
  -- the bijection of the sheets
  have hU : ∀ y, g₀ y ∈ ⋃ j, sheetMiddle F'.model j ↔ y ∈ ⋃ i, sheetMiddle F.model i := fun y => by
    rw [← symm_last_mem_support_iff, ← symm_last_mem_support_iff,
      show F'.motion.last.symm (g₀ y) = e (F.motion.last.symm y) from
        F'.motion.last.symm_apply_apply _, hcar.mem_support_iff]
  obtain ⟨σ, hσ⟩ := exists_equiv_of_closedFamilies g₀ (isClosed_sheetMiddle F.model)
    (isClosed_sheetMiddle F'.model) (eq_of_mem_sheetMiddle F.model)
    (eq_of_mem_sheetMiddle F'.model) (isConnected_sheetMiddle F.model)
    (isConnected_sheetMiddle F'.model) hU
  have hhalf : ∀ {u : EuclideanHalfSpace 1}, Manifold.halfLineCoord u ≤ η / 2 →
      Manifold.halfLineCoord u ≤ η := fun h => h.trans (by linarith)
  have hexact : ∀ c u, Manifold.halfLineCoord u ≤ η / 2 → ∀ z r,
      g (F.model.band (F.model.owner c) (F.model.rim c (u, z), r)) =
        F'.model.band (F'.model.owner c) (F'.model.rim c (u, z), r) := fun c u hu z r => by
    rw [hprod c u ((hhalf hu).trans (min_le_left _ _)), hgc _ hu,
      hprod' c u ((hhalf hu).trans (min_le_right _ _))]
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) ≤ η := by simp [hη.le]
  have howner : ∀ c, σ (F.model.owner c) = F'.model.owner c := fun c => by
    have hmem : F.model.band (F.model.owner c) (F.model.rim c (Manifold.halfLineMk 0, 1), 0) ∈
        sheetMiddle F.model (F.model.owner c) := mem_range_self _
    refine eq_of_mem_sheetMiddle F'.model _ _ _ ((hσ _ _).2 hmem)
      ⟨F'.model.rim c (Manifold.halfLineMk 0, 1), ?_⟩
    change F'.model.band _ _ = g₀ _
    rw [hprod c _ (h0.trans (min_le_left _ _)), hfoot,
      hprod' c _ (h0.trans (min_le_right _ _))]
  have hmid : ∀ i y, g y ∈ sheetMiddle F'.model (σ i) ↔ y ∈ sheetMiddle F.model i := fun i => by
    refine hgset _ _ (hσ i) (fun p hp => ⟨fun h => ?_, fun h => ?_⟩)
      fun p hp => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, z, rfl, hz⟩ := htrace i p (hp.trans (min_le_left _ _)) h
      exact ⟨F.model.rim c (Manifold.halfLineMk 0, z), (hprod c _ (h0.trans (min_le_left _ _))
        z 0).trans (by rw [← hz])⟩
    · obtain ⟨c, z, rfl, hz⟩ := htrace i (Manifold.halfLineMk 0, p.2)
        (h0.trans (min_le_left _ _)) h
      exact ⟨F.model.rim c (p.1, z), (hprod c _ (hp.trans (min_le_left _ _)) z 0).trans
        (by rw [← hz])⟩
    · obtain ⟨c, z, hc, hz⟩ := htrace' (σ i) p (hp.trans (min_le_right _ _)) h
      rw [← hc]
      exact ⟨F'.model.rim c (Manifold.halfLineMk 0, z), (hprod' c _ (h0.trans (min_le_right _ _))
        z 0).trans (by rw [← hz])⟩
    · obtain ⟨c, z, hc, hz⟩ := htrace' (σ i) (Manifold.halfLineMk 0, p.2)
        (h0.trans (min_le_right _ _)) h
      rw [← hc]
      exact ⟨F'.model.rim c (p.1, z), (hprod' c _ (hp.trans (min_le_right _ _)) z 0).trans
        (by rw [← hz])⟩
  choose ψ hψ using fun i => exists_sheetHomeomorph F.model F'.model g (hmid i)
  have halg : ∀ i, F'.model.algebra (σ i) = F.model.algebra i := fun i => by
    have := F.model.connectedSpace i
    obtain ⟨x⟩ : Nonempty (F.model.sheet i).carrier := ConnectedSpace.toNonempty
    obtain ⟨w, hw⟩ := (hσ i _).2 (mem_range_self x : F.model.band i (x, 0) ∈ sheetMiddle F.model i)
    have hs : F.motion.last.symm (F.model.band i (x, 0)) ∈ W.support :=
      symm_last_mem_support_iff _ |>.2 (mem_iUnion.2 ⟨i, mem_range_self x⟩)
    have hs' : F'.motion.last.symm (F'.model.band (σ i) (w, 0)) ∈ W'.support :=
      symm_last_mem_support_iff _ |>.2 (mem_iUnion.2 ⟨σ i, mem_range_self w⟩)
    have heq : F'.motion.last.symm (F'.model.band (σ i) (w, 0)) =
        e (F.motion.last.symm (F.model.band i (x, 0))) :=
      (congrArg F'.motion.last.symm hw).trans (F'.motion.last.symm_apply_apply _)
    rw [← F'.colour_eq (σ i) w hs', ← F.colour_eq i x hs, ← hcar.colour_eq ⟨_, hs⟩]
    exact congrArg W'.colour (Subtype.ext heq)
  -- along the segments over the collar
  have hagree : ∀ i x, F.model.band i (x, 0) ∈
      V.doubleCollar '' {p | Manifold.halfLineCoord p.1 < η / 2} →
      (∀ r, g (F.model.band i (x, r)) = F'.model.band (σ i) (ψ i x, r)) ∧
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ i) x := by
    rintro i x ⟨⟨u, v⟩, hu, hx⟩
    have huη : Manifold.halfLineCoord u ≤ η₁ :=
      (hhalf (le_of_lt (show Manifold.halfLineCoord u < η / 2 from hu))).trans (min_le_left _ _)
    obtain ⟨c, z, rfl, rfl⟩ := htrace i (u, v) huη ⟨x, hx.symm⟩
    obtain rfl : x = F.model.rim c (u, z) := congrArg Prod.fst
      ((isOpenEmbedding_band F.model _).injective (hx.symm.trans (hprod c u huη z 0).symm))
    have key : ∀ᶠ q in 𝓝 (u, z), ∀ r,
        g (F.model.band (F.model.owner c) (F.model.rim c q, r)) =
            F'.model.band (σ (F.model.owner c)) (ψ _ (F.model.rim c q), r) ∧
          F'.model.band (σ (F.model.owner c)) (ψ _ (F.model.rim c q), 0) =
            F'.model.band (F'.model.owner c) (F'.model.rim c q, 0) := by
      filter_upwards [((Manifold.continuous_halfLineCoord.comp continuous_fst).isOpen_preimage _
        isOpen_Iio).mem_nhds (show (u, z) ∈ _ from hu)] with ⟨u', z'⟩ (hu' : _ < η / 2) r
      have he := (hψ _ (F.model.rim c (u', z'))).symm.trans (hexact c u' hu'.le z' 0)
      exact ⟨(hexact c u' hu'.le z' r).trans (band_eq_of_middle_eq F'.model he r).symm, he⟩
    refine ⟨fun r => (key.self_of_nhds r).1, (F.model.isLocalDiffeomorph_rim c _).of_comp_right ?_⟩
    exact isLocalDiffeomorphAt_of_middle_eq F'.model c (howner c).symm
      (key.mono fun q hq => (hq 0).2)
  refine ⟨η, hη, g, σ, ψ, hgc, hgaway, hψ, howner, halg, hexact, hagree, fun i => ?_⟩
  -- the positive sides
  have := F.model.connectedSpace i
  obtain ⟨x₀⟩ : Nonempty (F.model.sheet i).carrier := ConnectedSpace.toNonempty
  have hext : ∀ {x₁},
      (∀ᶠ r in 𝓝[>] (0 : ℝ), g (F.model.band i (x₁, r)) ∈ F'.model.band (σ i) '' {q | 0 < q.2}) →
      ∀ x, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        g (F.model.band i (x, r)) ∈ F'.model.band (σ i) '' {q | 0 < q.2} :=
    fun h => eventually_upper_of_point (isOpenEmbedding_band F.model i).continuous
      (isOpenEmbedding_band F.model i).injective (isOpenEmbedding_band F'.model (σ i))
      g.continuous g.injective (ψ i).surjective (hψ i) h
  by_cases hci : ∃ c, F.model.owner c = i
  · obtain ⟨c, rfl⟩ := hci
    refine hext (x₁ := F.model.rim c (Manifold.halfLineMk 0, 1))
      (eventually_mem_nhdsWithin.mono fun r hr => ?_)
    rw [(hagree _ _ ⟨_, ?_, (hprod c _ (h0.trans (min_le_left _ _)) 1 0).symm⟩).1]
    · exact ⟨(_, r), hr, rfl⟩
    · show Manifold.halfLineCoord (Manifold.halfLineMk 0) < η / 2
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      positivity
  -- a sheet without circles stays off the collars
  have hK : ∀ (X : BordismB S.surface S'.surface),
      IsClosed (X.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η}) := fun X =>
    ((isCompact_depth_le η).image X.isOpenEmbedding_doubleCollar.continuous).isClosed
  have hy : F.model.band i (x₀, 0) ∉ V.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η} := by
    rintro ⟨p, hp, hpe⟩
    obtain ⟨c, -, hc, -⟩ := htrace i p (le_trans hp (min_le_left _ _)) ⟨x₀, hpe.symm⟩
    exact hci ⟨c, hc⟩
  have hy' : g₀ (F.model.band i (x₀, 0)) ∉
      V'.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η} := by
    rintro ⟨p, hp, hpe⟩
    obtain ⟨c, -, hc, -⟩ := htrace' (σ i) p (le_trans hp (min_le_right _ _))
      (hpe ▸ (hσ i _).2 (mem_range_self x₀))
    exact hci ⟨c, σ.injective ((howner c).trans hc)⟩
  have hg0x : g₀ (F.model.band i (x₀, 0)) = F'.model.band (σ i) (ψ i x₀, 0) :=
    (hgaway _ hy hy').symm.trans (hψ i x₀)
  have hint : F'.motion.last.symm (F'.model.band (σ i) (ψ i x₀, 0)) ∈
      (𝓡∂ (2 + 1)).interior V'.carrier := by
    refine ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hy' ?_
    have hb := (Manifold3.mem_boundary_iff_of_homeomorph F'.motion.last _).2 h
    rw [F'.motion.last.apply_symm_apply, ← V'.range_boundaryMap] at hb
    obtain ⟨v, hv⟩ := hb
    exact ⟨(Manifold.halfLineMk 0, v), h0, (V'.doubleCollar_zero v).trans (hv.trans hg0x.symm)⟩
  have htend : Tendsto (fun r => F.model.band i (x₀, r)) (𝓝[>] 0) (𝓝 (F.model.band i (x₀, 0))) :=
    (((isOpenEmbedding_band F.model i).continuous.comp
      (Continuous.prodMk_right x₀)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlow := (isOpenEmbedding_band F'.model (σ i)).isOpenMap.image_mem_nhds
    (eventually_lower_notMem_front F' hW' (σ i) (ψ i x₀) hint)
  have hnear := htend.eventually ((((hK V).isOpen_compl.eventually_mem hy).and
    (g₀.continuous.continuousAt.eventually_mem ((hK V').isOpen_compl.mem_nhds hy'))).and
      ((g₀.continuous.continuousAt.eventually_mem (hg0x ▸ hlow)).and
        (F.motion.last.symm.continuous.continuousAt.eventually
          (hcar.mem_front_iff _ ((symm_last_mem_support_iff _).2
            (mem_iUnion.2 ⟨i, mem_range_self x₀⟩))))))
  refine hext (x₁ := x₀) ?_
  filter_upwards [hnear, (F.front i x₀).1, self_mem_nhdsWithin] with r
    ⟨⟨h1, h1'⟩, ⟨⟨w, s⟩, hs, hse⟩, hf⟩ hfr (hr : 0 < r)
  rw [hgaway _ h1 h1']
  refine ⟨(w, s), ?_, hse⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · refine absurd ?_ (hs hneg)
    rw [hse, show F'.motion.last.symm (g₀ (F.model.band i (x₀, r))) =
      e (F.motion.last.symm (F.model.band i (x₀, r))) from F'.motion.last.symm_apply_apply _]
    exact hf.2 hfr
  · obtain ⟨x, hx⟩ := (hσ i _).1 (hse ▸ mem_range_self w : g₀ (F.model.band i (x₀, r)) ∈
      sheetMiddle F'.model (σ i))
    exact absurd (congrArg Prod.snd ((isOpenEmbedding_band F.model i).injective hx)).symm hr.ne'
  · exact hpos

end FieldTheoryResults.RTDefect

end
