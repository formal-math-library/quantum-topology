/-
Systems killed by a planar cut are joined by isotopies and exchanges avoiding the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.MOV.BandPotential
import Canon.Lemmas.FloerAnalysis.MOV.PlanarCut
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Return
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Disjoint
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange

/-!
# Systems in the kernel of a planar cut

On a surface with two punctures, the basepoints, let `x` be a cut system with bands and with a ray
between the punctures off it, a planar cut.  A system each of whose curves is killed by the
crossing cocycle is joined to `x` by isotopies and by exchanges of one curve which leave the two
punctures in one piece of the complement: a killed curve meeting `x` returns to one curve of `x`
with the same level, and surgery along the returning arc gives such an exchange, after which the
system crosses `x` less.

The punctures are described by the sets which reach both of them.

## Main definitions

* `FloerAnalysis.MOV.IsCutBy`, `FloerAnalysis.MOV.IsReachExchange`,
  `FloerAnalysis.MOV.ReachJoined`: bookkeeping of the proof.

## Main results

* `FloerAnalysis.MOV.reachJoined_of_killed`.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology unitInterval

namespace FloerAnalysis.MOV

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- A diffeomorphism which moves only points of a compact set. -/
def MovesCompactly (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : Prop :=
  ∃ K, IsCompact K ∧ ∀ p ∉ K, ψ p = p

/-- The property `reach` of sets is kept by diffeomorphisms moving only points of compact sets. -/
def IsEndProperty (reach : Set F → Prop) : Prop :=
  ∀ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, MovesCompactly ψ → ∀ C, reach C → reach (ψ '' C)

/-- The planar cut `Q` is that of the system `x`: its circles are the middles of bands about the
curves of `x`, and the sets of the plane part which reach both punctures are those which come
close to zero and infinity. -/
structure IsCutBy (x : CutVertex n F) (reach : Set F → Prop) (Q : PlanarCut F (Fin n)) : Prop where
  exists_band : ∀ i, ∃ e : ℝ × ℝ → F, ∃ he : IsAnnularBand (𝓡 2) e, ∃ δ > 0,
    (he.parallel 0).range = (x.curve i).range ∧
      Q.walls.nbhd (some i) = e '' (univ ×ˢ Ioo (-δ) δ) ∧
      ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-δ) δ → (Q.walls.coord (some i) (e q) < 0 ↔ q.2 < 0) ∧
        (Q.walls.coord (some i) (e q) = 0 ↔ q.2 = 0)
  reach_iff : ∀ C ⊆ Q.walls.cutSpace, reach C ↔
    (0 : ℂ) ∈ closure (Q.chart '' C) ∧ ¬Bornology.IsBounded (Q.chart '' C)

/-- The system `y` has the curve `i` of `x` exchanged for a disjoint one, and a connected set
reaching both punctures misses all these curves. -/
def IsReachExchange (reach : Set F → Prop) (i : Fin n) (x y : CutVertex n F) : Prop :=
  CutVertex.IsDisjointStepAt i x y ∧ ∃ C, IsPreconnected C ∧ reach C ∧
    Disjoint C ((⋃ l, (x.curve l).range) ∪ (y.curve i).range)

/-- Isotopies and exchanges keeping the punctures in one piece lead from one system to the
other. -/
def ReachJoined (reach : Set F → Prop) : CutVertex n F → CutVertex n F → Prop :=
  Relation.ReflTransGen fun x y =>
    x.IsIsotopyStep y ∨ ∃ i, IsReachExchange reach i x y

omit [IsManifold (𝓡 2) ∞ F] in
/-- A word of twists moves only points of a compact set. -/
theorem movesCompactly_toDiffeomorph (w : List (SignedBand F)) :
    MovesCompactly (TwistWord.toDiffeomorph w) := by
  induction w with
  | nil => exact ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  | cons b w ih =>
    obtain ⟨K, hK, hfix⟩ := ih
    have hstrip : b.band '' (univ ×ˢ Icc (-1) 1) =
        b.band '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
      rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
      refine ⟨(Int.fract t, u), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hu⟩, ?_⟩
      exact Periodic.sub_int_mul_eq (f := fun v => b.band (v, u))
        (fun v => b.isAnnularBand.periodic v u) ⌊t⌋ (x := t) |> fun h => by simpa using h
    refine ⟨b.band '' (univ ×ˢ Icc (-1) 1) ∪ K, (IsCompact.union (hstrip ▸
      (isCompact_Icc.prod isCompact_Icc).image b.isAnnularBand.contMDiff.continuous) hK),
      fun p hp => ?_⟩
    simp only [mem_union, not_or] at hp
    change TwistWord.toDiffeomorph w (b.twist p) = p
    have hb : b.twist p = p := by
      by_cases hx : p ∈ range b.band
      · obtain ⟨q, rfl⟩ := hx
        exact Band.twist_apply_of_notMem_Icc b.isAnnularBand _ fun hq =>
          hp.1 ⟨q, ⟨trivial, by linarith [hq.1], by linarith [hq.2]⟩, rfl⟩
      · exact Band.twist_of_notMem hx _
    rw [hb, hfix p hp.2]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The inverse of a diffeomorphism moving only points of a compact set is one. -/
theorem MovesCompactly.symm {ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (h : MovesCompactly ψ) :
    MovesCompactly ψ.symm :=
  let ⟨K, hK, hfix⟩ := h
  ⟨K, hK, fun p hp => by conv_lhs => rw [← hfix p hp, ψ.symm_apply_apply]⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Composites of diffeomorphisms moving only points of compact sets are such. -/
theorem MovesCompactly.trans {ψ χ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (h : MovesCompactly ψ)
    (h' : MovesCompactly χ) : MovesCompactly (ψ.trans χ) :=
  let ⟨K, hK, hfix⟩ := h
  let ⟨L, hL, hfix'⟩ := h'
  ⟨K ∪ L, hK.union hL, fun p hp => by
    simp only [mem_union, not_or] at hp
    change χ (ψ p) = p
    rw [hfix p hp.1, hfix' p hp.2]⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An isotopy with compact support ends in a diffeomorphism moving only such points. -/
theorem movesCompactly_of_isotopy {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (h : IsCompactlyIsotopicToId (𝓡 2) φ) : MovesCompactly φ := by
  obtain ⟨Φ, -, -, -, h1, K, hK, hfix⟩ := h
  exact ⟨K, hK, fun p hp => by rw [← h1]; exact hfix 1 p hp⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Diffeomorphisms moving only points of compact sets map joined systems to joined ones. -/
theorem ReachJoined.map {reach : Set F → Prop} (hreach : IsEndProperty reach)
    {ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hψ : MovesCompactly ψ) {x y : CutVertex n F}
    (h : ReachJoined reach x y) : ReachJoined reach (x.map ψ) (y.map ψ) := by
  refine Relation.ReflTransGen.lift (fun z : CutVertex n F => z.map ψ) (fun a b hab => ?_) _ _ h
  rcases hab with hab | ⟨i, hd, C, hC, hCr, hCd⟩
  · exact .inl (hab.map ψ)
  refine .inr ⟨i, hd.map ψ, ψ '' C, hC.image _ ψ.contMDiff.continuous.continuousOn,
    hreach ψ hψ C hCr, ?_⟩
  simp only [CutVertex.range_map_curve, ← image_iUnion, ← image_union]
  exact disjoint_image_of_injective ψ.injective hCd

variable {x : CutVertex n F} {reach : Set F → Prop} {Q : PlanarCut F (Fin n)}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The walls of the circles are the curves. -/
theorem IsCutBy.wall_eq (h : IsCutBy x reach Q) (i : Fin n) :
    Q.walls.wall (some i) = (x.curve i).range := by
  obtain ⟨e, he, δ, hδ, hr, hn, hc⟩ := h.exists_band i
  rw [← hr]
  ext p
  constructor
  · rintro ⟨hp, hp0⟩
    obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := hn.subset hp
    obtain rfl : s = 0 := (hc (t, s) hs).2.1 hp0
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    exact ⟨hn.symm.subset ⟨(t, 0), ⟨trivial, h0⟩, rfl⟩, (hc (t, 0) h0).2.2 rfl⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The plane part is the complement of the curves. -/
theorem IsCutBy.mem_cutSpace (h : IsCutBy x reach Q) {p : F} :
    p ∈ Q.walls.cutSpace ↔ ∀ l, p ∉ (x.curve l).range := by
  simp [Walls.cutSpace, h.wall_eq]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A set missing all curves lies in the plane part. -/
theorem IsCutBy.subset_cutSpace (h : IsCutBy x reach Q) {S : Set F}
    (hS : ∀ l, Disjoint (x.curve l).range S) : S ⊆ Q.walls.cutSpace := fun _ hp =>
  h.mem_cutSpace.2 fun l hl => disjoint_left.1 (hS l) hl hp

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The level does not change at the curves. -/
theorem wallLevel_cocycle_eq_one {p : F} {i : Fin n}
    (hp : p ∈ Q.walls.nbhd (some i)) (q : F) : wallLevel (Q.walls.cocycle p q) = 1 := by
  by_cases h : q ∈ Q.walls.nbhd (some i)
  · rw [Q.walls.cocycle_eq hp h, map_zpow]
    simp [wallLevel]
  · rw [Walls.cocycle, dif_neg fun hex => ?_, map_one]
    obtain ⟨j, hj, hj'⟩ := hex
    exact h (Q.walls.index_eq hp hj ▸ hj')

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- **The kernel is kept.** If the system `x` exchanged at `i` is the image of `x` under `ψ`, the
preimages of killed sets are killed. -/
theorem killed_preimage (h : IsCutBy x reach Q) (hreach : IsEndProperty reach) {i : Fin n}
    {x' : CutVertex n F} (hx : IsReachExchange reach i x x') {ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hψ : MovesCompactly ψ) (hψx : ∀ l, ψ '' (x.curve l).range = (x'.curve l).range) {S : Set F}
    (hS : Killed Q.walls.cocycle S) : Killed Q.walls.cocycle (ψ.symm '' S) := by
  set φ : F → F → FreeGroup (Option (Fin n)) :=
    fun a b => Q.walls.cocycle (ψ.symm a) (ψ.symm b) with hφd
  have hφ : IsLocalCocycle φ :=
    isLocalCocycle_comap Q.walls.isLocalCocycle ψ.symm.contMDiff.continuous
  suffices hk : Killed φ S by
    have hc : ∀ p, ψ.symm (ψ p) = p := ψ.symm_apply_apply
    exact Killed.map_homeomorph ψ.symm.toHomeomorph (A := S)
      (by simpa [hφd] using hk)
  refine Q.killed_of_killed hφ (fun l => ?_) hS
  obtain ⟨e, he, δ, hδ, hr, hn, -⟩ := h.exists_band l
  rw [hn]
  refine exists_potential_band hφ he.contMDiff.continuous he.isLocalDiffeomorph.isOpenMap
    he.periodic (fun q q' hq => ?_) hδ ?_
  · obtain ⟨e2, k, hk⟩ := he.injective_mod q q' hq
    exact ⟨k, by ext; exacts [hk, e2.symm]⟩
  suffices hl : Killed Q.walls.cocycle (ψ.symm '' (x.curve l).range) by
    have := hl.comap ψ.symm.contMDiff.continuous
    exact (show (he.parallel 0).range = range fun t => e (t, 0) from rfl) ▸ hr ▸ this
  rcases eq_or_ne l i with rfl | hl
  · -- the preimage of the exchanged curve is off the curves
    obtain ⟨⟨hd, hsame⟩, C, hC, hCr, hCd⟩ := hx
    have hoff : ∀ j, Disjoint (x.curve j).range (ψ.symm '' (x.curve l).range) := fun j => by
      rw [← disjoint_image_iff (f := ⇑ψ) ψ.injective, hψx, image_image]
      simp only [ψ.apply_symm_apply, image_id']
      rcases eq_or_ne j l with rfl | hj
      · exact hd.symm
      · rw [← hsame j hj]
        exact x.isCutSystem.1 hj
    have hCc : ψ.symm '' C ⊆ Q.walls.cutSpace := h.subset_cutSpace fun j => by
      rw [← disjoint_image_iff (f := ⇑ψ) ψ.injective, hψx, image_image]
      simp only [ψ.apply_symm_apply, image_id']
      refine (hCd.mono_right ?_).symm
      rcases eq_or_ne j l with rfl | hj
      · exact subset_union_right
      · exact (hsame j hj).symm.subset.trans
          (subset_union_of_subset_left (subset_iUnion (fun j => (x.curve j).range) j) _)
    obtain ⟨h0, hb⟩ := (h.reach_iff _ hCc).1 (hreach ψ.symm hψ.symm C hCr)
    refine Q.killed_of_isPreconnected
      ((x.curve l).isCompact_range.image ψ.symm.contMDiff.continuous) (h.subset_cutSpace hoff)
      (hC.image _ ψ.symm.contMDiff.continuous.continuousOn) hCc
      (disjoint_image_of_injective ψ.symm.injective (hCd.mono_right ?_)) h0 hb
    exact subset_union_of_subset_left (subset_iUnion (fun j => (x.curve j).range) l) _
  · -- the others stay
    have e' : ψ.symm '' (x.curve l).range = (x.curve l).range := by
      conv_lhs => rw [hx.1.2 l hl, ← hψx l, image_image]
      simp only [ψ.symm_apply_apply, image_id']
    rw [e', ← h.wall_eq l]
    exact ⟨fun _ => 1, fun p hp => eventually_nhdsWithin_of_forall fun q hq => by
      rw [Q.walls.cocycle_eq hp.1 hq.1]
      simp [Walls.side, hp.2, hq.2]⟩

/-- A curve off `x` which leaves the complement of the other curves connected and kills the level
gives an exchange, carried out by a diffeomorphism. -/
theorem exists_exchange [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsCutBy x reach Q) (hreach : IsEndProperty reach) (i : Fin n)
    (γ : SimpleClosedCurve (𝓡 2) F) (hγ : ∀ l, Disjoint (x.curve l).range γ.range)
    (hpre : IsPreconnected (x.complExcept i \ γ.range))
    (hk : Killed (fun a b => wallLevel (Q.walls.cocycle a b)) γ.range) :
    ∃ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, MovesCompactly ψ ∧ ReachJoined reach x (x.map ψ) ∧
      ψ '' (x.curve i).range = γ.range ∧
      (∀ l, l ≠ i → ψ '' (x.curve l).range = (x.curve l).range) ∧
      ∀ S, Killed Q.walls.cocycle S → Killed Q.walls.cocycle (ψ.symm '' S) := by
  classical
  set c : Fin n → SimpleClosedCurve (𝓡 2) F := fun l => if l = i then γ else x.curve l
  have hci : c i = γ := if_pos rfl
  have hcl : ∀ l, l ≠ i → c l = x.curve l := fun l hl => if_neg hl
  have hcompl : (⋃ l, (c l).range)ᶜ = x.complExcept i \ γ.range := by
    ext p
    simp only [CutVertex.complExcept, mem_compl_iff, mem_iUnion, Set.mem_sdiff, mem_singleton_iff,
      exists_prop]
    constructor
    · exact fun h => ⟨fun ⟨l, hl, hp⟩ => h ⟨l, (hcl l hl).symm ▸ hp⟩,
        fun hp => h ⟨i, hci.symm ▸ hp⟩⟩
    · rintro ⟨h1, h2⟩ ⟨l, hp⟩
      rcases eq_or_ne l i with rfl | hl
      · exact h2 (hci ▸ hp)
      · exact h1 ⟨l, hl, hcl l hl ▸ hp⟩
  have hcut : IsCutSystem c := by
    refine ⟨fun j l hjl => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [hci, hcl l hjl.symm]
        exact (hγ l).symm
      · rcases eq_or_ne l i with rfl | hl
        · rw [hci, hcl j hj]
          exact hγ j
        · rw [hcl j hj, hcl l hl]
          exact x.isCutSystem.1 hjl
    · rw [hcompl]
      refine ⟨?_, hpre⟩
      by_contra hemp
      refine x.maximal γ hγ ?_
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [show (⋃ l, (x.curve l).range)ᶜ \ γ.range = ∅ from subset_empty_iff.1 (hemp ▸
        sdiff_subset_sdiff_left (x.complExcept_diff_range i ▸ sdiff_subset))]
      exact isPreconnected_empty
  set y := CutVertex.ofCutSystem o x hcut
  obtain ⟨C, hC, hCc, hCd, h0, hb⟩ :=
    Q.exists_isPreconnected_of_killed γ.isCompact_range (h.subset_cutSpace hγ) hk
  have hstep : IsReachExchange reach i x y := by
    refine ⟨⟨show Disjoint _ (c i).range from hci ▸ hγ i, fun j hj =>
      show _ = (c j).range from (hcl j hj).symm ▸ rfl⟩, C, hC, (h.reach_iff C hCc).2 ⟨h0, hb⟩, ?_⟩
    refine disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun l => ?_, ?_⟩
    · exact disjoint_left.2 fun p hp hp' => h.mem_cutSpace.1 (hCc hp) l hp'
    · show Disjoint C (c i).range
      rwa [hci]
  obtain ⟨w, g, -, hg, hwg⟩ := exists_word_image_eq o x.isCutSystem y.isCutSystem
  obtain ⟨φ, rfl⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  set ψ := (TwistWord.toDiffeomorph w).trans φ
  have hψc : MovesCompactly ψ :=
    (movesCompactly_toDiffeomorph w).trans (movesCompactly_of_isotopy hg)
  have hψx : ∀ l, ψ '' (x.curve l).range = (y.curve l).range := fun l => by
    rw [← hwg l, image_image]
    rfl
  refine ⟨ψ, hψc, (Relation.ReflTransGen.single (.inr ⟨i, hstep⟩)).trans
      (Relation.ReflTransGen.single (.inl (CutVertex.IsIsotopyStep.of_range_eq (Equiv.refl _)
        fun l => by rw [Equiv.refl_apply, CutVertex.range_map_curve, hψx]))),
    (hψx i).trans (congrArg _ hci), fun l hl => (hψx l).trans (congrArg _ (hcl l hl)),
    fun S hS => killed_preimage h hreach hstep hψc hψx hS⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Isotopies keep killed curves. -/
theorem killed_image_of_isotopy {G : Type*} [Group G] {φ : F → F → G} (hφ : IsLocalCocycle φ)
    {g : F → F} (hg : IsCompactlyIsotopicToId (𝓡 2) g) {S : Set F} (hS : Killed φ S) :
    Killed φ (g '' S) := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hg
  have hK : Continuous fun p : I × S => Φ p.1 p.2 := hΦ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have he : (fun z : S => Φ (1 : I) (z : F)) = Φ 1 ∘ Subtype.val := rfl
  have := Killed.of_homotopy hφ hK (he ▸ (Φ 1).toHomeomorph.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal) (by simpa [h0] using hS)
  rwa [image_eq_range]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The kernel property passes along isotopy steps. -/
theorem killed_of_isIsotopyStep {G : Type*} [Group G] {φ : F → F → G} (hφ : IsLocalCocycle φ)
    {y z : CutVertex n F} (h : y.IsIsotopyStep z) (hy : ∀ k, Killed φ (y.curve k).range)
    (k : Fin n) : Killed φ (z.curve k).range := by
  obtain ⟨g, perm, hg, hgy⟩ := h
  rw [← perm.apply_symm_apply k, ← hgy]
  exact killed_image_of_isotopy hφ hg (hy _)

/-- A killed curve transverse to `x` and meeting it returns to one of its curves from the same
side, with the same level, and then misses a pushed copy of that curve. -/
theorem exists_levelReturn (o : ManifoldOrientation (𝓡 2) F) (h : IsCutBy x reach Q)
    {b : SimpleClosedCurve (𝓡 2) F} {u : F → FreeGroup (Option (Fin n))}
    (hu : ∀ p ∈ b.range, ∀ᶠ q in 𝓝[b.range] p, u p = Q.walls.cocycle p q * u q)
    (ht : ∀ l, (x.curve l).IsTransverse b)
    (hmeet : ∃ l, ((x.curve l).range ∩ b.range).Nonempty) :
    ∃ i φ₀ φ₁, φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ b φ₀ ∈ (x.curve i).range ∧ b φ₁ ∈ (x.curve i).range ∧
      wallLevel (u (b φ₀)) = wallLevel (u (b φ₁)) ∧
      (∀ t ∈ Ioo φ₀ φ₁, ∀ l, b t ∉ (x.curve l).range) ∧
      ∀ U : Set F, IsOpen U → (x.curve i).range ⊆ U →
        ∃ g, IsIsotopicToIdIn (𝓡 2) U g ∧ Disjoint (g '' (x.curve i).range) (x.curve i).range ∧
          ∀ t ∈ Icc φ₀ φ₁, b t ∉ g '' (x.curve i).range := by
  choose e he δ hδ hr hn hc using h.exists_band
  have hbc : Continuous b.toFun := b.contMDiff_toFun.continuous
  have hsides : ∀ i t, b t ∈ (x.curve i).range → ∃ s : Bool,
      Q.walls.IsCrossing b.toFun (some i) s t ∧
      (∀ᶠ v in 𝓝[>] t, b v ∈ e i '' (univ ×ˢ signSide s)) ∧
        ∀ᶠ v in 𝓝[<] t, b v ∈ e i '' (univ ×ˢ signSide !s) := by
    intro i t hbt
    obtain ⟨s, h₁, h₂⟩ := (he i).exists_sides_of_isTransverse
      ((ht i).of_range_eq (hr i) rfl) (hr i ▸ hbt)
    have hw : b t ∈ Q.walls.wall (some i) := h.wall_eq i ▸ hbt
    have hev := (hbc.tendsto t).eventually ((Q.walls.isOpen_nbhd _).mem_nhds hw.1)
    have key : ∀ v (s : Bool), b v ∈ Q.walls.nbhd (some i) → b v ∈ e i '' (univ ×ˢ signSide s) →
        (Q.walls.coord (some i) (b v) < 0 ↔ s = false) := by
      rintro v s hv hvs
      obtain ⟨q, ⟨-, hq⟩, hq'⟩ := (hn i).subset hv
      rw [← hq'] at hvs ⊢
      rw [(he i).apply_mem_image_prod_iff] at hvs
      rw [(hc i q hq).1]
      cases s <;> simp only [signSide, Bool.false_eq_true, if_false, if_true, mem_Ioi, mem_Iio]
        at hvs <;> simp [hvs, hvs.le]
    refine ⟨s, ⟨hw, ?_, ?_⟩, h₁, h₂⟩
    · filter_upwards [h₂, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
      exact (key v _ hv' hv).trans (by cases s <;> simp)
    · filter_upwards [h₁, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
      exact key v _ hv' hv
  have hν : IsLocalCocycle.Follows Q.walls.cocycle b.toFun (u ∘ b.toFun) := fun t =>
    (tendsto_nhdsWithin_iff.2 ⟨hbc.tendsto t, Eventually.of_forall fun v => mem_range_self v⟩
      ).eventually (hu _ (mem_range_self t))
  obtain ⟨φ₀, φ₁, i, s, hlt, hlt', hc₀, hc₁, hfree, hlev⟩ :=
    Walls.exists_return hbc b.periodic hν (fun t => by simp [b.periodic t])
      (fun t i hti => let ⟨s, hs, _⟩ := hsides i t (h.wall_eq i ▸ hti); ⟨s, hs⟩)
      (fun c d => ((finite_iUnion fun l => finite_crossings o (ht l) c d)).subset fun t htI =>
        let ⟨l, hl⟩ := htI.2; mem_iUnion.2 ⟨l, htI.1, h.wall_eq l ▸ hl⟩)
      (by
        obtain ⟨l, p, hp, t, rfl⟩ := hmeet
        exact ⟨t, l, (h.wall_eq l).symm ▸ hp⟩)
  have hp : b φ₀ ∈ (x.curve i).range := h.wall_eq i ▸ hc₀.1
  have hq : b φ₁ ∈ (x.curve i).range := h.wall_eq i ▸ hc₁.1
  obtain ⟨s₀, hs₀, h₀, -⟩ := hsides i φ₀ hp
  obtain ⟨s₁, hs₁, -, h₁⟩ := hsides i φ₁ hq
  obtain rfl : s = s₀ := hc₀.unique hs₀
  obtain rfl : (!s) = s₁ := hc₁.unique hs₁
  rw [Bool.not_not] at h₁
  refine ⟨i, φ₀, φ₁, hlt, hlt', hp, hq, hlev, fun t htI l => h.wall_eq l ▸ hfree t htI l,
    fun U hU hsub => ?_⟩
  obtain ⟨g, hg, hg₁, hg₂⟩ := (he i).exists_push_off_arc o (g := b)
    (fun t htI hm => hfree t htI i (h.wall_eq i ▸ (hr i ▸ hm))) s h₀ h₁ hU ((hr i).symm ▸ hsub)
  exact ⟨g, hg, hr i ▸ hg₁, hr i ▸ hg₂⟩

/-- A killed system meeting `x` is, up to a diffeomorphism which gives a joined system, a killed
one with fewer crossings with `x`. -/
theorem exists_crossings_lt [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsCutBy x reach Q) (hreach : IsEndProperty reach) {y : CutVertex n F}
    (hy : ∀ k, Killed Q.walls.cocycle (y.curve k).range)
    (ht : ∀ l k, (x.curve l).IsTransverse (y.curve k))
    (hmeet : ∃ l k, ((x.curve l).range ∩ (y.curve k).range).Nonempty) :
    ∃ (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (z : CutVertex n F), MovesCompactly ψ ∧
      ReachJoined reach x (x.map ψ) ∧ (z.map ψ).IsIsotopyStep y ∧
      (∀ k, Killed Q.walls.cocycle (z.curve k).range) ∧
      (∀ l k, (x.curve l).IsTransverse (z.curve k)) ∧
      CutVertex.crossings x z < CutVertex.crossings x y := by
  obtain ⟨l₀, k, hlk⟩ := hmeet
  obtain ⟨u, hu⟩ := hy k
  obtain ⟨i, φ₀, φ₁, hlt, hφlt, hp, hq, hlev, hfree, hpush⟩ :=
    exists_levelReturn o h hu (fun l => ht l k) ⟨l₀, hlk⟩
  set a := x.curve i with ha
  set b := y.curve k with hb
  have hpq : b φ₀ ≠ b φ₁ := fun e => hlt.ne
    (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hφlt⟩ e)
  set U := x.complExcept i with hU
  have hUo : IsOpen U := x.isOpen_complExcept i
  have haU : a.range ⊆ U := x.range_subset_complExcept i
  -- the copy of `a` pushed off the returning arc
  obtain ⟨g₀, hg₀, hda, hab'⟩ := hpush U hUo haU
  obtain ⟨φ, rfl⟩ := hg₀.exists_diffeomorph
  set a' := a.mapDiffeomorph φ with ha'
  have ha'r : a'.range = φ '' a.range := a.range_mapDiffeomorph φ
  have hφfix : ∀ l, l ≠ i → ∀ p ∈ (x.curve l).range, φ p = p := fun l hl p hp =>
    hg₀.apply_of_notMem fun hm =>
      disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl l hl) hp hm
  have hφU : φ '' U = U := image_eq_of_eqOn_compl φ.bijective fun p hp => hg₀.apply_of_notMem hp
  have ha'U : a'.range ⊆ U := ha'r ▸ (image_mono haU).trans hφU.subset
  -- a dual of `a`, off the ends of the arc
  obtain ⟨d₀, hd₀, htd, hd1⟩ := exists_dual o hUo haU
    (by rw [hU, ha, CutVertex.complExcept_diff_range]; exact x.isCutSystem.2.isPreconnected)
  obtain ⟨e, he, hed, heU⟩ := exists_annularBand_subset o hUo hd₀
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (he.eventually_ncard_eq o (g := a) (hed.symm ▸ htd.symm))
  obtain ⟨r, hrI, hrS, hrb⟩ := he.exists_isTransverse_parallel (fun _ : Unit => b) hδ
    (toFinite ({bandHeight e (b φ₀), bandHeight e (b φ₁)} : Set ℝ))
  obtain ⟨hra, hcard⟩ := hev (show dist r 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
  set d := he.parallel r
  rw [hed, inter_comm d.range, inter_comm d₀.range, hd1] at hcard
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hcard
  have hdn : b φ₀ ∉ d.range ∧ b φ₁ ∉ d.range := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hrS
    exact ⟨fun h => hrS.1 (he.mem_range_parallel_iff.1 h).2.symm,
      fun h => hrS.2 (he.mem_range_parallel_iff.1 h).2.symm⟩
  have hwd : w ∈ d.range := (hw ▸ mem_singleton w : w ∈ a.range ∩ d.range).2
  have hdU : d.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : d.range ⊆ range e).trans heU
  obtain ⟨x₀, x₁, hx, hx', hends, hodd⟩ := exists_arc_odd hw hp hq hpq
    (fun h => hdn.1 (h ▸ hwd)) (fun h => hdn.2 (h ▸ hwd)) (S := b.toFun '' Ioo φ₀ φ₁)
    ((finite_inter_range o (hrb ()).symm).subset
      (inter_subset_inter_left _ (image_subset_range _ _)))
    (disjoint_left.2 fun z ⟨t, htI, hz⟩ hza => hfree t htI i (hz ▸ hza))
  have hxb : a x₀ ∈ b.range := by
    rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> exact ⟨_, e.symm⟩
  -- a parallel of `b` which crosses the arc of `a` less
  set V := y.complExcept k with hV
  obtain ⟨f, hf, hfb, hfV⟩ := exists_annularBand_subset o (y.isOpen_complExcept k)
    (y.range_subset_complExcept k)
  rw [← hb] at hfb
  have hta : ∀ l, (hf.parallel 0).IsTransverse (x.curve l) := fun l => hfb.symm ▸ (ht l k).symm
  obtain ⟨ρ, hρ, hevb⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun l => hf.eventually_ncard_eq o (hta l))
  obtain ⟨r', hr', hrρ, -, hrcard⟩ := hf.exists_parallel_arc o (g := a) (hta i) hx hx'
    (hfb.symm ▸ hxb) hρ
  set b' := hf.parallel r'
  have htb' : ∀ l, b'.IsTransverse (x.curve l) ∧
      (b'.range ∩ (x.curve l).range).ncard = (b.range ∩ (x.curve l).range).ncard := fun l => by
    obtain ⟨h₁, h₂⟩ := hevb (show dist r' 0 < ρ by rwa [Real.dist_eq, sub_zero]) l
    exact ⟨h₁, by rw [h₂, hfb]⟩
  have hbd : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr')
  obtain ⟨g₁, hg₁, hmove⟩ :=
    exists_isIsotopicToIdIn_parallel o (y.isOpen_complExcept k) hf hfV 0 r'
  obtain ⟨χ, rfl⟩ := hg₁.exists_diffeomorph
  set y' := y.map χ with hy'
  have hy'k : (y'.curve k).range = b'.range := by
    rw [CutVertex.range_map_curve, ← hb, ← hfb, SimpleClosedCurve.range, SimpleClosedCurve.range,
      ← range_comp]
    exact congrArg range (funext hmove)
  have hy'j : ∀ j, j ≠ k → (y'.curve j).range = (y.curve j).range := fun j hj => by
    rw [CutVertex.range_map_curve]
    refine (image_congr fun p hp => ?_).trans (image_id _)
    exact hg₁.apply_of_notMem fun hm =>
      disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl j hj) hp hm
  -- about the ends of the arc the level is constant
  set L := wallLevel (u (b φ₀)) with hL
  have hcorner : ∀ p ∈ ({b φ₀, b φ₁} : Set F), ∃ C, IsCompact C ∧ p ∈ interior C ∧
      C ⊆ Q.walls.nbhd (some i) ∧ ∀ q ∈ C ∩ b.range, wallLevel (u q) = L := by
    intro p hp'
    have hpa : p ∈ a.range := by rcases hp' with rfl | rfl <;> assumption
    have hpn : p ∈ Q.walls.nbhd (some i) := ((h.wall_eq i).symm.subset hpa).1
    have hpb : p ∈ b.range := by rcases hp' with rfl | rfl <;> exact mem_range_self _
    have hpL : wallLevel (u p) = L := by
      rcases hp' with rfl | rfl
      exacts [rfl, hlev.symm]
    obtain ⟨O, hO, hsubO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hu p hpb)
    obtain ⟨O', hO'O, hO'o, hpO'⟩ := mem_nhds_iff.1
      (inter_mem hO ((Q.walls.isOpen_nbhd (some i)).mem_nhds hpn))
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
    obtain ⟨C, hC, hpC, hCO⟩ := exists_compact_subset hO'o hpO'
    refine ⟨C, hC, hpC, fun q hq => (hO'O (hCO hq)).2, fun q hq => ?_⟩
    have he' := hsubO ⟨(hO'O (hCO hq.1)).1, hq.2⟩
    rw [← hpL, show u p = Q.walls.cocycle p q * u q from he', map_mul,
      wallLevel_cocycle_eq_one hpn, one_mul]
  obtain ⟨C₀, hC₀, hp₀, hC₀n, hC₀L⟩ := hcorner (b φ₀) (Or.inl rfl)
  obtain ⟨C₁, hC₁, hp₁, hC₁n, hC₁L⟩ := hcorner (b φ₁) (Or.inr rfl)
  -- the surgery
  set K := (((Uᶜ ∪ a'.range) ∪ (d.range ∪ b'.range) ∪ Vᶜ) ∪
    (interior C₀ ∪ interior C₁)ᶜ) with hKdef
  have hKc : IsClosed K := (((hUo.isClosed_compl.union a'.isCompact_range.isClosed).union
    (d.isCompact_range.isClosed.union b'.isCompact_range.isClosed)).union
      (y.isOpen_complExcept k).isClosed_compl).union
        (isOpen_interior.union isOpen_interior).isClosed_compl
  have hnK : ∀ φ' ∈ ({φ₀, φ₁} : Set ℝ), b φ' ∉ K := fun φ' hφ' => by
    have hba : b φ' ∈ a.range := by rcases hφ' with rfl | rfl <;> assumption
    rintro ((((h | h) | (h | h)) | h) | h)
    · exact h (haU hba)
    · refine hab' φ' ?_ (ha'r ▸ h)
      rcases hφ' with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases hφ' with rfl | rfl
      · exact hdn.1 h
      · exact hdn.2 h
    · exact disjoint_left.1 hbd ⟨φ', rfl⟩ h
    · exact h (y.range_subset_complExcept k ⟨φ', rfl⟩)
    · rcases hφ' with rfl | rfl
      exacts [h (Or.inl hp₀), h (Or.inr hp₁)]
  have hend : a x₀ ∉ K ∧ a x₁ ∉ K := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] <;>
      exact ⟨hnK _ (by simp), hnK _ (by simp)⟩
  obtain ⟨γ, -, hγK, hγt⟩ := exists_surgery_inter o isOpen_univ (subset_univ a.range)
    (subset_univ b.range) (ht i k) hx hx' hlt hφlt hends (fun t ht => hfree t ht i) hKc hend.1
    hend.2
  have hres : ∀ S ⊆ K, γ.range ∩ S = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S :=
    fun S hS => by
      have hk := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
  have hsub : a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁ ⊆ U := by
    refine union_subset ((image_subset_range _ _).trans haU) ?_
    rintro _ ⟨t, htI, rfl⟩ hm
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hm
    exact hfree t htI l hl
  have hKU : Uᶜ ⊆ K :=
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hKd : d.range ⊆ K :=
    subset_union_left.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hKb : b'.range ⊆ K :=
    subset_union_right.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hKV : Vᶜ ⊆ K := subset_union_right.trans subset_union_left
  have hKa' : a'.range ⊆ K :=
    subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hγU : γ.range ⊆ U := fun p hp => by_contra fun hn =>
    hn (hsub ((hres _ hKU).subset ⟨hp, hn⟩).1)
  -- it kills the level
  have hγlev : Killed (fun p q => wallLevel (Q.walls.cocycle p q)) γ.range := by
    refine Killed.mono (Killed.union (S := b.toFun '' Icc φ₀ φ₁) (T := a.range ∪ (C₀ ∪ C₁))
      (u := fun p => wallLevel (u p)) (v := fun _ => L)
      (isCompact_Icc.image b.contMDiff_toFun.continuous).isClosed
      (a.isCompact_range.isClosed.union (hC₀.isClosed.union hC₁.isClosed))
      (fun p hp => ((hu p (image_subset_range _ _ hp)).filter_mono
        (nhdsWithin_mono p (image_subset_range _ _))).mono fun q hq => by simp [hq])
      (fun p hp => Eventually.of_forall fun q => ?_) ?_) fun p hpγ => ?_
    · have hpn : p ∈ Q.walls.nbhd (some i) := by
        rcases hp with hp | hp | hp
        exacts [((h.wall_eq i).symm.subset hp).1, hC₀n hp, hC₁n hp]
      show L = _ * L
      rw [wallLevel_cocycle_eq_one hpn, one_mul]
    · rintro _ ⟨⟨t, htI, rfl⟩, hp | hp | hp⟩
      · rcases eq_or_lt_of_le htI.1 with rfl | h0
        · rfl
        rcases eq_or_lt_of_le htI.2 with rfl | h1
        · exact hlev.symm
        exact absurd hp (hfree t ⟨h0, h1⟩ i)
      · exact hC₀L _ ⟨hp, mem_range_self _⟩
      · exact hC₁L _ ⟨hp, mem_range_self _⟩
    · by_cases hpC : p ∈ interior C₀ ∪ interior C₁
      · exact Or.inr (Or.inr (hpC.imp (interior_subset (s := C₀) ·) (interior_subset (s := C₁) ·)))
      · rcases ((hres _ subset_union_right).subset ⟨hpγ, hpC⟩).1 with hp | hp
        · exact Or.inr (Or.inl (image_subset_range _ _ hp))
        · exact Or.inl (image_mono Ioo_subset_Icc_self hp)
  have hγa' : Disjoint a'.range γ.range := disjoint_left.2 fun p hpa hp => by
    obtain ⟨h | ⟨t, htI, rfl⟩, -⟩ := (hres a'.range hKa').subset ⟨hp, hpa⟩
    · exact disjoint_left.1 hda (ha'r ▸ hpa) (image_subset_range _ _ h)
    · exact hab' t (Ioo_subset_Icc_self htI) (ha'r ▸ hpa)
  have hnγ : IsPreconnected (U \ γ.range) := by
    refine isPreconnected_diff_of_odd o hUo (x.isPreconnected_complExcept i) hγU hdU
      (hγt d hKd hra.symm (hrb ()).symm) ?_
    rwa [hres _ hKd]
  -- the replacement, pulled back to a curve off `a`
  set γ₀ := γ.mapDiffeomorph φ.symm with hγ₀
  have hγ₀r : φ '' γ₀.range = γ.range := by
    rw [SimpleClosedCurve.range_mapDiffeomorph, image_image]
    exact (image_congr fun p _ => φ.apply_symm_apply p).trans (image_id _)
  have hγ₀x : ∀ l, Disjoint (x.curve l).range γ₀.range := fun l =>
      disjoint_left.2 fun p hpx hp' => by
    have hm : φ p ∈ γ.range := hγ₀r ▸ mem_image_of_mem φ hp'
    rcases eq_or_ne l i with rfl | hli
    · exact disjoint_left.1 hγa' (ha'r ▸ mem_image_of_mem φ hpx) hm
    · rw [hφfix l hli p hpx] at hm
      exact disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl l hli) hpx (hγU hm)
  have hnγ₀ : IsPreconnected (U \ γ₀.range) := by
    convert hnγ.image φ.symm φ.symm.contMDiff.continuous.continuousOn using 1
    rw [image_sdiff (f := ⇑φ.symm) φ.symm.injective, ← hγ₀r]
    nth_rw 2 [← hφU]
    simp only [image_image, Diffeomorph.symm_apply_apply, image_id']
  obtain ⟨g', hg', hl', -⟩ := hg₀.isCompactlyIsotopicToId.isIsotopicToIdIn_univ.exists_inverse
  have hg'eq : g' '' γ.range = γ₀.range := by rw [← hγ₀r, hl'.image_image]
  have hγ₀lev : Killed (fun p q => wallLevel (Q.walls.cocycle p q)) γ₀.range :=
    hg'eq ▸ killed_image_of_isotopy (isLocalCocycle_map Q.walls.isLocalCocycle wallLevel)
      hg'.isCompactlyIsotopicToId hγlev
  obtain ⟨ψ₀, hψ₀c, hψ₀j, hψ₀i, hψ₀l, hψ₀k⟩ := exists_exchange o h hreach i γ₀ hγ₀x hnγ₀ hγ₀lev
  set ψ := ψ₀.trans φ with hψd
  have hψ : ∀ S, ψ '' S = φ '' (ψ₀ '' S) := fun S => (image_image φ ψ₀ S).symm
  have hφc : MovesCompactly φ := movesCompactly_of_isotopy hg₀.isCompactlyIsotopicToId
  have hψi : ψ '' a.range = γ.range := by rw [hψ, hψ₀i, hγ₀r]
  have hψl : ∀ l, l ≠ i → ψ '' (x.curve l).range = (x.curve l).range := fun l hl => by
    rw [hψ, hψ₀l l hl]
    exact (image_congr (hφfix l hl)).trans (image_id _)
  have hy'n : y.IsIsotopyStep y' := y.isIsotopyStep_map hg₁.isCompactlyIsotopicToId
  have hjoin : ReachJoined reach x (x.map ψ) := hψ₀j.trans (Relation.ReflTransGen.single (.inl
    ⟨φ, Equiv.refl _, hg₀.isCompactlyIsotopicToId, fun l => by
      rw [Equiv.refl_apply, CutVertex.range_map_curve, CutVertex.range_map_curve, hψ]⟩))
  have hback : ((y'.map ψ.symm).map ψ).IsIsotopyStep y :=
    (CutVertex.IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => by
      simp only [CutVertex.range_map_curve, image_image, Equiv.refl_apply]
      exact (image_congr fun p _ => ψ.apply_symm_apply p).trans (image_id _)).trans hy'n.symm
  have hkill : ∀ j, Killed Q.walls.cocycle ((y'.map ψ.symm).curve j).range := fun j => by
    rw [CutVertex.range_map_curve]
    have hW := Q.walls.isLocalCocycle
    have h1 : Killed Q.walls.cocycle (g' '' (y'.curve j).range) :=
      killed_image_of_isotopy hW hg'.isCompactlyIsotopicToId
        (killed_of_isIsotopyStep hW hy'n hy j)
    have h2 := hψ₀k _ h1
    rwa [show g' '' (y'.curve j).range = φ.symm '' (y'.curve j).range from
      image_congr fun p _ => by conv_lhs => rw [← φ.apply_symm_apply p, hl'],
      image_image] at h2
  refine ⟨ψ, y'.map ψ.symm, hψ₀c.trans hφc, hjoin, hback, hkill, ?_, ?_⟩
  · -- transversality
    have htγ : ∀ j, γ.IsTransverse (y'.curve j) := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · exact ((hγt b' hKb (htb' i).1.symm
          (SimpleClosedCurve.isTransverse_of_disjoint hbd)).symm.of_range_eq hy'k rfl).symm
      · refine ((hγt (y.curve j) (fun p hp => hKV fun hm =>
          disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl j hj) hp hm) (ht i j)
          (SimpleClosedCurve.isTransverse_of_disjoint (y.isCutSystem.1 hj.symm))).symm.of_range_eq
            (hy'j j hj) rfl).symm
    have hty' : ∀ l j, (x.curve l).IsTransverse (y'.curve j) := fun l j => by
      rcases eq_or_ne j k with rfl | hj
      · exact ((htb' l).1.of_range_eq hy'k rfl).symm
      · exact ((ht l j).symm.of_range_eq (hy'j j hj) rfl).symm
    intro l j
    have hlj : ((x.curve l).mapDiffeomorph ψ).IsTransverse (y'.curve j) := by
      rcases eq_or_ne l i with rfl | hl
      · exact (htγ j).of_range_eq (by rw [SimpleClosedCurve.range_mapDiffeomorph, ← ha, hψi]) rfl
      · exact (hty' l j).of_range_eq (by rw [SimpleClosedCurve.range_mapDiffeomorph, hψl l hl]) rfl
    convert hlj.mapDiffeomorph ψ.symm using 1
    · exact SimpleClosedCurve.ext_toFun (funext fun t => (ψ.symm_apply_apply _).symm)
    · rfl
  · -- fewer crossings
    have hval : ∀ l j, ((x.curve l).range ∩ ((y'.map ψ.symm).curve j).range).ncard =
        (ψ '' (x.curve l).range ∩ (y'.curve j).range).ncard := fun l j => by
      rw [← ncard_image_of_injective _ ψ.injective, image_inter ψ.injective,
        CutVertex.range_map_curve, image_image]
      congr 2
      exact (image_congr fun p _ => ψ.apply_symm_apply p).trans (image_id _)
    have hk : (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard := by
      have hfin := finite_inter_range o (ht i k)
      have heq : γ.range ∩ b'.range = b'.range ∩ a.toFun '' Ioo x₀ x₁ := by
        rw [hres _ hKb, union_inter_distrib_right, inter_comm,
          (hbd.mono_left (image_subset_range _ _)).inter_eq, union_empty]
      rw [heq]
      refine lt_of_le_of_lt hrcard ?_
      rw [hfb]
      refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
      obtain ⟨t, htI, hta'⟩ := (h ⟨⟨x₀, rfl⟩, hxb⟩).2
      obtain ⟨m, hm⟩ := a.injective_mod x₀ t hta'.symm
      rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
        Int.cast_zero, add_zero] at hm
      linarith [htI.1]
    have hle : ∀ l j, ((x.curve l).range ∩ ((y'.map ψ.symm).curve j).range).ncard ≤
        ((x.curve l).range ∩ (y.curve j).range).ncard := fun l j => by
      rw [hval]
      rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne j k with rfl | hj
      · rw [← ha, hψi, hy'k]
        exact hk.le
      · rw [← ha, hψi, hy'j j hj,
          hres _ fun p hp => hKV fun hm =>
            disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl j hj) hp hm,
          union_inter_distrib_right,
          ((y.isCutSystem.1 hj.symm).mono_left (image_subset_range _ _)).inter_eq, union_empty]
        exact ncard_le_ncard (inter_subset_inter_left _ (image_subset_range _ _))
          (finite_inter_range o (ht _ j))
      · rw [hψl l hl, hy'k, inter_comm, (htb' l).2, inter_comm]
      · rw [hψl l hl, hy'j j hj]
    unfold CutVertex.crossings
    refine Finset.sum_lt_sum (fun l _ => Finset.sum_le_sum fun j _ => hle l j)
      ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun j _ => hle i j) ⟨k, Finset.mem_univ k, ?_⟩⟩
    rw [hval, ← ha, hψi, hy'k]
    exact hk

/-- A killed system each of whose curves is a curve of `x` or misses them all is joined to
`x`. -/
theorem reachJoined_of_disjoint [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsCutBy x reach Q) (hreach : IsEndProperty reach) (y : CutVertex n F)
    (hy : ∀ k, Killed Q.walls.cocycle (y.curve k).range)
    (hd : ∀ l k, (y.curve k).range = (x.curve l).range ∨
      Disjoint (x.curve l).range (y.curve k).range) : ReachJoined reach x y := by
  obtain ⟨m, hm⟩ : ∃ m, {k | ∀ l, (y.curve k).range ≠ (x.curve l).range}.ncard = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    rcases eq_empty_or_nonempty {k | ∀ l, (y.curve k).range ≠ (x.curve l).range} with h0 | ⟨k, hk⟩
    · -- the systems agree up to numbering
      have hall : ∀ k, ∃ l, (y.curve k).range = (x.curve l).range := fun k => by
        by_contra hn
        push Not at hn
        exact (eq_empty_iff_forall_notMem.1 h0) k hn
      choose perm hperm using hall
      have hinj : Injective perm := fun a b hab => by_contra fun hne => by
        have hd : Disjoint (y.curve a).range (y.curve b).range := y.isCutSystem.1 hne
        rw [hperm a, hperm b, hab, disjoint_self, bot_eq_empty] at hd
        exact (range_nonempty _).ne_empty hd
      refine Relation.ReflTransGen.single (.inl (CutVertex.IsIsotopyStep.of_range_eq
        (Equiv.ofBijective perm hinj.bijective_of_finite).symm fun l => ?_))
      rw [hperm]
      exact congrArg (fun j => (x.curve j).range)
        ((Equiv.ofBijective perm hinj.bijective_of_finite).apply_symm_apply l).symm
    have hk' : ∀ l, Disjoint (x.curve l).range (y.curve k).range := fun l =>
      (hd l k).resolve_left (hk l)
    obtain ⟨i, hi, hpre⟩ := x.exists_isPreconnected_exchange o y k hk'
    obtain ⟨ψ, hψc, hψj, hψi, hψl, hψk⟩ := exists_exchange o h hreach i (y.curve k) hk' hpre
      ((hy k).map_hom wallLevel)
    have hback : ∀ {S T : Set F}, ψ '' S = T → ψ.symm '' T = S := fun {S T} e => by
      rw [← e, image_image]
      exact (image_congr fun p _ => ψ.symm_apply_apply p).trans (image_id _)
    set z := y.map ψ.symm with hz
    have hsame : ∀ l j, (y.curve j).range = (x.curve l).range →
        (z.curve j).range = (x.curve l).range := fun l j e => by
      have hli : l ≠ i := fun h => hi j (h ▸ e)
      rw [CutVertex.range_map_curve, e, hback (hψl l hli)]
    have hzk : (z.curve k).range = (x.curve i).range := by
      rw [CutVertex.range_map_curve, hback hψi]
    have hzy : ∀ l j, (z.curve j).range = (x.curve l).range ∨
        Disjoint (x.curve l).range (z.curve j).range := fun l j => by
      rcases eq_or_ne j k with rfl | hjk
      · rcases eq_or_ne l i with rfl | hli
        · exact .inl hzk
        · exact .inr (hzk ▸ x.isCutSystem.1 hli)
      rcases eq_or_ne l i with rfl | hli
      · refine .inr ?_
        rw [CutVertex.range_map_curve, ← hback hψi]
        exact disjoint_image_of_injective ψ.symm.injective (y.isCutSystem.1 hjk.symm)
      rcases hd l j with e | e
      · exact .inl (hsame l j e)
      · refine .inr ?_
        rw [CutVertex.range_map_curve, ← hback (hψl l hli)]
        exact disjoint_image_of_injective ψ.symm.injective e
    have hzkill : ∀ j, Killed Q.walls.cocycle (z.curve j).range := fun j => by
      rw [CutVertex.range_map_curve]
      exact hψk _ (hy j)
    have hxz := ih _ (hm ▸ ncard_lt_ncard ⟨fun j hj l e => hj l (hsame l j e),
      fun hsub => hsub hk i hzk⟩ (toFinite _)) z hzkill hzy rfl
    refine hψj.trans ((hxz.map hreach hψc).trans (Relation.ReflTransGen.single (.inl
      (CutVertex.IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => ?_))))
    simp only [hz, CutVertex.range_map_curve, image_image, Equiv.refl_apply]
    exact (image_congr fun p _ => ψ.apply_symm_apply p).trans (image_id _)

/-- **Killed systems.** A system whose curves are killed by the crossing cocycle of the cut is
joined to it. -/
theorem reachJoined_of_killed [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsCutBy x reach Q) (hreach : IsEndProperty reach) (y : CutVertex n F)
    (hy : ∀ k, Killed Q.walls.cocycle (y.curve k).range) : ReachJoined reach x y := by
  suffices key : ∀ m, ∀ z : CutVertex n F, (∀ k, Killed Q.walls.cocycle (z.curve k).range) →
      (∀ l k, (x.curve l).IsTransverse (z.curve k)) → CutVertex.crossings x z = m →
      ReachJoined reach x z by
    obtain ⟨z, hz, ht⟩ := CutVertex.exists_isTransverse o x y
    exact (key _ z (killed_of_isIsotopyStep Q.walls.isLocalCocycle hz hy) ht rfl).trans
      (Relation.ReflTransGen.single (.inl hz.symm))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hz ht hm
    by_cases hmeet : ∃ l k, ((x.curve l).range ∩ (z.curve k).range).Nonempty
    · obtain ⟨ψ, w, hψc, hψj, hwz, hw, hwt, hlt⟩ := exists_crossings_lt o h hreach hz ht hmeet
      exact hψj.trans (((ih _ (hm ▸ hlt) w hw hwt rfl).map hreach hψc).trans
        (Relation.ReflTransGen.single (.inl hwz)))
    · push Not at hmeet
      exact reachJoined_of_disjoint o h hreach z hz fun l k =>
        .inr (disjoint_iff_inter_eq_empty.2 (hmeet l k))

end FloerAnalysis.MOV

end
