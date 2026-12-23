import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingSlide

/-!
# The values of a smoothing near the walls

A smoothing moves the vectors of the strata of the fibres, stratum by stratum, by maps into the
coordinates below one bound, and within a width that depends continuously on the parameter these
commute with the moves of the radial coordinates and with the projections to the deeper strata.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsSmoothingValue`: such maps with a bound and a width.

## Main results

* `exists_isSmoothingValue`: every smoothing has them.
-/

open Set Filter Function Bundle HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The maps `mv` of a smoothing `S` along the frames `β`, with a bound `N` for the coordinates of
the moved vectors and a width `ε` of their bands. -/
structure IsSmoothingValue (β : C(ExtSimplex l, X.TopFrame)) (S : SmoothingGraph k l) (N : ℕ)
    (ε : ExtSimplex l → ℝ)
    (mv : Fin (k + 1) → ExtSimplex l × PointVector → PointVector) : Prop where
  le : k ≤ N
  eq : ∀ j, S j = (fun p ↦ (p, mv j p)) '' X.smoothingDomain β j
  injOn : ∀ j s, InjOn (fun q ↦ mv j (s, q))
    {q | ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j}
  smooth : ∀ j s₀, ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
    ∃ (M : ℕ) (Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ)), k ≤ M ∧ IsSmoothFamily U Ψ ∧
      ∀ s ∈ U, ∀ q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
        ∃ e v : Fin M → ℝ, q = (extendZero M e, extendZero M v) ∧
          mv j (s, q) = (extendZero N (Ψ s e), extendZero N (fderiv ℝ (Ψ s) e v))
  support : ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j → ∀ p,
    p ∉ stratumCoords k (j : ℕ) \ freeSlots k ∨ N ≤ p →
      (mv j (s, q)).1 p = 0 ∧ (mv j (s, q)).2 p = 0
  nonneg : ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
    ∀ p < k - (j : ℕ), 0 ≤ (mv j (s, q)).1 p
  bounded : ∃ R, ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
    ∀ p, |(mv j (s, q)).1 p| ≤ R
  continuous : Continuous ε
  pos : ∀ s, 0 < ε s
  slide : ∀ s (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q,
    ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
    q.1 (radialCoord k i) < ε s →
      ((mv j (s, q)).1 (radialCoord k i) = q.1 (radialCoord k i) ∧
        (mv j (s, q)).2 (radialCoord k i) = q.2 (radialCoord k i)) ∧
      (((β s).proj, ((stratumCoords k ((i : ℕ) + 1)).indicator q.1,
          (stratumCoords k ((i : ℕ) + 1)).indicator q.2)) ∈
          X.toStructuredShape.linkVectors (Fin.last k) i.succ ∧
        mv i.succ (s, ((stratumCoords k ((i : ℕ) + 1)).indicator q.1,
          (stratumCoords k ((i : ℕ) + 1)).indicator q.2)) =
            ((stratumCoords k ((i : ℕ) + 1)).indicator (mv j (s, q)).1,
              (stratumCoords k ((i : ℕ) + 1)).indicator (mv j (s, q)).2)) ∧
      ∀ a b, 0 ≤ a → a < ε s →
        ((β s).proj, (update q.1 (radialCoord k i) a, update q.2 (radialCoord k i) b)) ∈
            X.toStructuredShape.linkVectors (Fin.last k) j ∧
          mv j (s, (update q.1 (radialCoord k i) a, update q.2 (radialCoord k i) b)) =
            (update (mv j (s, q)).1 (radialCoord k i) a,
              update (mv j (s, q)).2 (radialCoord k i) b)
  radial_lt : ∀ s (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q,
    ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
    (mv j (s, q)).1 (radialCoord k i) < ε s →
      q.1 (radialCoord k i) = (mv j (s, q)).1 (radialCoord k i)

variable {X} {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l}

/-- A smoothing has a width that depends continuously on the parameter, within which the fibres
and the moved fibres are collared at all the walls. -/
theorem exists_collarWidth (hS : X.IsSmoothing β S) :
    ∃ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) ∧
      (∀ s : ExtSimplex l, (t, s) ∈
        boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) ∧
      ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
        ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
          (∀ s, (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ ↦ ε s)
            (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
            (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
              (j.castLE (Nat.succ_le_succ i.isLt.le)))
            (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j)) ∧
          ∃ εS : (Fin n → ℝ) × ExtSimplex l → ℝ, (∀ s, ε s ≤ εS (t, s)) ∧
            X.below.toStructuredShape.IsCollared i j εS (X.smoothedCylinder β S i.succ)
              (X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le)))
              (X.smoothedWalls β S i j) := by
  obtain ⟨t, hh, ht⟩ := exists_time_linkIntervalsOver n k l
  refine ⟨t, hh, ht, ?_⟩
  choose εS hεc hεpos hcol' using fun (i : Fin k) (j : Fin ((i : ℕ) + 1)) ↦
    (hS.isTuple_cylinder).2.2.2.1 i j 0
  have hεt : ∀ i j, Continuous fun s ↦ εS i j (t, s) := fun i j ↦
    (hεc i j).comp_continuous (continuous_const.prodMk continuous_id) ht
  let W : ExtSimplex l → Set ℝ := fun s ↦ {c | 0 < c ∧
    ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), c ≤ εS i j (t, s) ∧
      (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ ↦ c)
        (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
        (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
          (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j)}
  have hconv : ∀ s, Convex ℝ (W s) := fun s ↦ convex_iff_ordConnected.2 ⟨fun c hc d hd v hv ↦
    ⟨hc.1.trans_le hv.1, fun i j ↦ ⟨hv.2.trans (hd.2 i j).1, fun z hz ↦
      (hd.2 i j).2 z (hz.trans_le hv.2)⟩⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv fun s₁ ↦ by
    obtain ⟨U, -, c₁, hU, hsU, hc₁, -, hcolU⟩ :=
      (X.isLinkBundle (Fin.last k)).2.2.2 (β s₁).proj
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₁ ∧ ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
        c < εS i j (t, s₁) :=
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc₁)).and
        (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hεpos i j _ (ht s₁))))
    obtain ⟨c, ⟨hcc, hcS⟩, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨c, ?_⟩
    filter_upwards [(OrthonormalFrameB.continuous_proj.comp β.continuous).continuousAt
      |>.preimage_mem_nhds (hU.mem_nhds hsU), eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
        ((hεt i j).tendsto s₁).eventually (lt_mem_nhds (hcS i j))] with s hs hsε
    exact ⟨hc0, fun i j ↦ ⟨(hsε i j).le, fun z hz ↦
      (hcolU (β s) hs).1 i j z (hz.trans hcc)⟩⟩
  exact ⟨g, g.continuous, fun s ↦ (hg s).1, fun i j ↦ ⟨fun s ↦ ((hg s).2 i j).2,
    εS i j, fun s ↦ ((hg s).2 i j).1, hcol' i j⟩⟩

/-- A vector of a stratum of a fibre goes to a vector of the moved stratum, at every time. -/
theorem exists_mem_smoothedCylinder {j : Fin (k + 1)} {s : ExtSimplex l} {q y : PointVector}
    (hS : X.IsSmoothing β S) (h : ((s, q), y) ∈ S j) {t : Fin n → ℝ}
    (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (ht : (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) :
    ∃ z ∈ X.smoothedCylinder β S j, z.1.1 = (y.1, t, s) ∧ z.1.2.1 = y.2 := by
  obtain ⟨⟨⟨q', b, wtot⟩, yv⟩, hl, heq⟩ :=
    ((StructuredSingularityDatum.exists_mem_iff_of_isSmoothingMap (hS.1 j)).1 (s, q)).1 ⟨y, h⟩
  obtain ⟨x, w⟩ := wtot
  obtain rfl : x = (β s).proj := congrArg Prod.fst heq
  obtain rfl : q' = q := congrArg Prod.snd heq
  refine ⟨(((y.1, t, s), (y.2, linkDirection n k b ((β s).basis.repr w))), yv),
    ⟨ht, hh, q', h, b, _, rfl, ?_⟩, rfl, rfl⟩
  exact (congrArg (fun v ↦ ((q', (b, (⟨(β s).proj, v⟩ : X.topBundle.Total))), yv) ∈
    X.link (Fin.last k) j) (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl

/-- A vector of the fibre with vanishing radial coordinate of codimension `i + 1` lies over its
projection, and the smoothing moves the projection to that of the moved vector. -/
theorem exists_wall_projection (hS : X.IsSmoothing β S) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    {s : ExtSimplex l} {t : Fin n → ℝ} (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (ht : (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l))
    {c : ℝ} (hc : 0 < c)
    (hcol : (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ ↦ c)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
    {e p : PointVector} (hep : ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (he1 : e.1 (radialCoord k i) = 0) (he2 : e.2 (radialCoord k i) = 0) :
    ((s, ((stratumCoords k ((i : ℕ) + 1)).indicator e.1,
      (stratumCoords k ((i : ℕ) + 1)).indicator e.2)),
      ((stratumCoords k ((i : ℕ) + 1)).indicator p.1,
        (stratumCoords k ((i : ℕ) + 1)).indicator p.2)) ∈ S i.succ := by
  obtain ⟨t₀, hh₀, ht₀⟩ := exists_mem_boxFamily_linkIntervals n k
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨⟨⟨e', b, wtot⟩, yv⟩, hl, heq⟩ :=
    ((StructuredSingularityDatum.exists_mem_iff_of_isSmoothingMap (hS.1 _)).1 (s, e)).1 ⟨p, hep⟩
  obtain ⟨x, w⟩ := wtot
  obtain rfl : x = (β s).proj := congrArg Prod.fst heq
  obtain rfl : e' = e := congrArg Prod.snd heq
  have hz := (X.mem_frameCylinder_iff (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) (β s)
    (ht₀ s₀) hh₀ e' b ((β s).basis.repr w) yv).2
    ((congrArg (fun v ↦ ((e', (b, (⟨(β s).proj, v⟩ : X.topBundle.Total))), yv) ∈
      X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl)
  obtain ⟨zS, hzS, zE, hzE, v, hv, a, b', -, -, h1, h2, -⟩ :=
    (hcol _ (by show e'.1 (radialCoord k i) < c; rw [he1]; exact hc)).1 hz
  obtain ⟨ι, hW, -, -, hι, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
  have hv' := hv
  rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hv'
  obtain ⟨q, hq, hq'⟩ := hv'
  obtain rfl : ι q = v := congrArg Prod.snd hq'
  obtain ⟨hI1, hI2, hr1, hr2⟩ := hι q hq
  rw [show q = (zS.1, zE.1.1) from congrArg Prod.fst hq'] at hI1 hI2 hr1 hr2 hv h1 h2
  have h1' : e'.1 = Pi.single (radialCoord k i) a + (ι (zS.1, zE.1.1)).1 := congrArg Prod.fst h1
  have h2' : e'.2 = Pi.single (radialCoord k i) b' + (ι (zS.1, zE.1.1)).2 := congrArg Prod.fst h2
  obtain rfl : a = 0 := by
    have := congrFun h1' (radialCoord k i)
    rw [he1, Pi.add_apply, Pi.single_eq_same, show (ι (zS.1, zE.1.1)).1 (radialCoord k i) = 0 from
      hr1, add_zero] at this
    exact this.symm
  obtain rfl : b' = 0 := by
    have := congrFun h2' (radialCoord k i)
    rw [he2, Pi.add_apply, Pi.single_eq_same, show (ι (zS.1, zE.1.1)).2 (radialCoord k i) = 0 from
      hr2, add_zero] at this
    exact this.symm
  simp only [Pi.single_zero, zero_add] at h1' h2'
  rw [← h1'] at hI1
  rw [← h2'] at hI2
  obtain ⟨-, -, hlw⟩ := hv
  rw [← hI1, ← hI2, show ι (zS.1, zE.1.1) = e' from Prod.ext h1'.symm h2'.symm] at hlw
  obtain ⟨-, -, bS, vS, -, hlS⟩ := hzS
  rw [← hI1, ← hI2] at hlS
  obtain ⟨σS, hσS, -⟩ := hS.1 i.succ
  have hdom : (s, ((stratumCoords k ((i : ℕ) + 1)).indicator e'.1,
      (stratumCoords k ((i : ℕ) + 1)).indicator e'.2)) ∈ X.smoothingDomain β i.succ :=
    ⟨_, hlS, rfl⟩
  set pS := σS (s, ((stratumCoords k ((i : ℕ) + 1)).indicator e'.1,
    (stratumCoords k ((i : ℕ) + 1)).indicator e'.2)) with hpS
  have hmem : ((s, ((stratumCoords k ((i : ℕ) + 1)).indicator e'.1,
      (stratumCoords k ((i : ℕ) + 1)).indicator e'.2)), pS) ∈ S i.succ :=
    hσS ▸ ⟨_, hdom, rfl⟩
  have hwall : ((((pS.1, (t, s)), (pS.2, 0)), zE.1.1), p) ∈ X.smoothedWalls β S i j :=
    ⟨ht, fun d hd ↦ ⟨hh d hd, rfl⟩, _, _, hmem, hlw, hep⟩
  obtain ⟨ι', hW', -, -, hι', -⟩ := (hS.isTuple_cylinder).2.2.1 i j 0
  rw [show X.smoothedWalls β S i j = _ from hW'] at hwall
  obtain ⟨q', hq'', hq'''⟩ := hwall
  obtain rfl : ι' q' = p := congrArg Prod.snd hq'''
  obtain ⟨hJ1, hJ2, -⟩ := hι' q' hq''
  rw [show q'.1.1.1 = pS.1 from congrArg (fun z ↦ z.1.1.1.1) hq'''] at hJ1
  rw [show q'.1.2.1 = pS.2 from congrArg (fun z ↦ z.1.1.2.1) hq'''] at hJ2
  rw [hJ1, hJ2]
  exact hmem

/-- **Every smoothing has values** in boundedly many coordinates, with a continuous width of
bands. -/
theorem exists_isSmoothingValue (hS : X.IsSmoothing β S) :
    ∃ N ε mv, IsSmoothingValue X β S N ε mv := by
  obtain ⟨t, hh, ht, ε, hεc, hεpos, hε⟩ := exists_collarWidth hS
  choose mv hmv _ hinj _ hsm using hS.1
  choose r τ _ hτ using (hS.isTuple_cylinder).1
  set N := max k (Finset.univ.sup r) with hN
  have hrN : ∀ j, r j ≤ N := fun j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  have hmem : ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ((s, q), mv j (s, q)) ∈ S j := fun j s q hq ↦ hmv j ▸ ⟨(s, q), hq, rfl⟩
  have huniq : ∀ j s q y, ((s, q), y) ∈ S j → mv j (s, q) = y := fun j s q y hy ↦ by
    rw [hmv j] at hy
    obtain ⟨p, -, hp⟩ := hy
    rw [← show p = (s, q) from congrArg Prod.fst hp]
    exact congrArg Prod.snd hp
  have hinj' : ∀ j s, InjOn (fun q ↦ mv j (s, q))
      {q | ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j} :=
    fun j s q hq q' hq' he ↦ congrArg Prod.snd (hinj j (show (s, q) ∈ X.smoothingDomain β j from hq)
      (show (s, q') ∈ X.smoothingDomain β j from hq') (Prod.ext rfl he))
  -- the moved vector is a vector of the double of the moved stratum
  have hcyl : ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ∃ x : cornerBundle (τ j 0).M (k - (j : ℕ)),
        (mv j (s, q)).1 = extendZero (r j) x.1.1.1 ∧
          (mv j (s, q)).2 = extendZero (r j) x.1.2.1 := fun j s q hq ↦ by
    obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_smoothedCylinder hS (hmem j s q hq) hh (ht s)
    obtain ⟨-, -, F, -, -, hG⟩ := hτ j 0
    rw [show X.smoothedCylinder β S j = _ from hG] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨x, (congrArg Prod.fst hz1).symm, hz2.symm⟩
  have hsupp : ∀ j s q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j → ∀ p,
      p ∉ stratumCoords k (j : ℕ) \ freeSlots k ∨ N ≤ p →
        (mv j (s, q)).1 p = 0 ∧ (mv j (s, q)).2 p = 0 := by
    intro j s q hq p hp
    rcases hp with hp | hp
    · by_cases hpf : p ∈ freeSlots k
      · obtain ⟨c, rfl⟩ := hpf
        exact (hS.1 j).apply_bodySlot (hmem j s q hq) c
      · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_smoothedCylinder hS (hmem j s q hq) hh (ht s)
        have h := (hS.isTuple_cylinder).2.1 j 0 z hz p fun h ↦ hp ⟨h, hpf⟩
        rw [congrArg Prod.fst hz1, hz2] at h
        exact h
    · obtain ⟨x, h1, h2⟩ := hcyl j s q hq
      have : ¬ p < r j := ((hrN j).trans hp).not_gt
      rw [h1, h2]
      exact ⟨dif_neg this, dif_neg this⟩
  refine ⟨N, ε, mv,
    { le := le_max_left _ _
      eq := hmv
      injOn := hinj'
      smooth := fun j s₀ ↦ ?_
      support := hsupp
      nonneg := fun j s q hq p hp ↦ ?_
      bounded := ?_
      continuous := hεc
      pos := hεpos
      slide := ?_
      radial_lt := ?_ }⟩
  · obtain ⟨U, hU, hsU, r₁, r₂, Ψ, hΨ, hspec⟩ := hsm j s₀
    let A := padTo (max r₁ k) r₁
    let B := padTo r₂ N
    have hΨ' : IsSmoothFamily U fun s e ↦ B (Ψ s (A e)) :=
      (hΨ.comp (IsSmoothFamily.of_contDiff A.contDiff)).comp_left B
    refine ⟨U, hU, hsU, max r₁ k, _, le_max_right _ _, hΨ', fun s hs q hq ↦ ?_⟩
    obtain ⟨e, v, he, hv⟩ := hspec (s, q) hq hs
    have hback : ∀ f : Fin r₁ → ℝ, A (padTo r₁ (max r₁ k) f) = f :=
      padTo_padTo (le_max_left _ _)
    refine ⟨padTo r₁ (max r₁ k) e, padTo r₁ (max r₁ k) v, ?_, ?_⟩
    · simpa only [extendZero_padTo_of_le (le_max_left r₁ k)] using he
    have hd : HasFDerivAt (fun f ↦ B (Ψ s (A f)))
        (B.comp ((fderiv ℝ (Ψ s) e).comp A)) (padTo r₁ (max r₁ k) e) := by
      refine B.hasFDerivAt.comp _ ?_
      have h1 := ((hΨ.1 s hs).differentiable (by simp)
        (A (padTo r₁ (max r₁ k) e))).hasFDerivAt.comp (padTo r₁ (max r₁ k) e) A.hasFDerivAt
      rwa [hback e] at h1
    have hz := fun p hp ↦ hsupp j s q hq p (Or.inr hp)
    rw [hv] at hz ⊢
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hback v]
    refine Prod.ext ?_ (extendZero_padTo fun p hp ↦ (hz p hp).2).symm
    show extendZero r₂ (Ψ s e) = extendZero N (B (Ψ s (A (padTo r₁ (max r₁ k) e))))
    rw [hback e]
    exact (extendZero_padTo fun p hp ↦ (hz p hp).1).symm
  · obtain ⟨x, h1, -⟩ := hcyl j s q hq
    rw [h1]
    unfold extendZero
    split_ifs with h
    · exact x.2.2 ⟨p, h⟩ hp
    · exact le_rfl
  · choose R hR using fun j ↦ isBounded_iff_forall_norm_le.1 (τ j 0).isBounded
    obtain ⟨C, hC⟩ := Finite.exists_le R
    refine ⟨max C 0, fun j s q hq p ↦ ?_⟩
    obtain ⟨x, h1, -⟩ := hcyl j s q hq
    rw [h1]
    unfold extendZero
    split_ifs with h
    · exact ((norm_le_pi_norm x.1.1.1 ⟨p, h⟩).trans
        ((hR j _ ⟨_, x.2.1.1, rfl⟩).trans (hC j))).trans (le_max_left _ _)
    · simp
  · intro s i jc hij q hq hr
    obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1), j.castLE (Nat.succ_le_succ i.isLt.le) = jc :=
      ⟨⟨jc, Nat.lt_succ_of_le hij⟩, Fin.ext rfl⟩
    obtain ⟨hcol, εS, hεS, hcol'⟩ := hε i j
    set rad := radialCoord k (i : ℕ) with hrad
    have hr0 : 0 ≤ q.1 rad := nonneg_of_mem_linkVectors hq (radialCoord_lt hij)
    have hq₀ := X.update_mem_linkVectors i j (hcol s) hq hr le_rfl (hεpos s) 0
    have hall := fun {a : ℝ} (ha : 0 ≤ a) (ha' : a < ε s) (b : ℝ) ↦
      X.update_mem_smoothing i j hS.1 ((hS.isTuple_cylinder).2.2.1 i j 0) (ht s)
        (mem_boxFamily_linkIntervals (ht s)) hh (fun i' j' ↦ (hε i' j').1 s) (hεS s) hcol'
        (hmem _ s _ hq₀) (update_self _ _ _) (update_self _ _ _) ha ha' b
    obtain ⟨hp1, hp2, hq'⟩ := hall hr0 hr (q.2 rad)
    simp only [← hrad, update_idem, update_eq_self] at hp1 hp2 hq'
    have hval := huniq _ _ _ _ hq'
    refine ⟨⟨?_, ?_⟩, ?_, fun a b ha ha' ↦ ⟨X.update_mem_linkVectors i j (hcol s) hq hr ha ha' b,
      ?_⟩⟩
    · rw [hval]
      exact update_self _ _ _
    · rw [hval]
      exact update_self _ _ _
    · have h := exists_wall_projection hS i j hh (ht s) (hεpos s) (hcol s) (hmem _ s _ hq₀)
        (update_self _ _ _) (update_self _ _ _)
      have hnot : rad ∉ stratumCoords k ((i : ℕ) + 1) := by
        rintro (h | ⟨h, -⟩) <;> simp only [hrad, radialCoord] at h <;> omega
      have hind : ∀ (f : ℕ → ℝ) (a : ℝ), (stratumCoords k ((i : ℕ) + 1)).indicator
          (update f rad a) = (stratumCoords k ((i : ℕ) + 1)).indicator f := fun f a ↦ by
        funext p
        by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
        · simp [indicator_of_mem hp, update_of_ne (fun e : p = rad ↦ hnot (e ▸ hp))]
        · simp [indicator_of_notMem hp]
      simp only [← hrad, hind] at h
      refine ⟨((StructuredSingularityDatum.exists_mem_iff_of_isSmoothingMap (hS.1 i.succ)).1
        (s, _)).1 ⟨_, h⟩, ?_⟩
      rw [huniq _ _ _ _ h, hval]
      simp only [hind]
    · obtain ⟨-, -, h⟩ := hall ha ha' b
      simp only [← hrad, update_idem] at h
      rw [huniq _ _ _ _ h, hval]
      simp only [update_idem]
  · intro s i jc hij q hq hr
    obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1), j.castLE (Nat.succ_le_succ i.isLt.le) = jc :=
      ⟨⟨jc, Nat.lt_succ_of_le hij⟩, Fin.ext rfl⟩
    obtain ⟨hcol, εS, hεS, hcol'⟩ := hε i j
    obtain ⟨ha, e₀, p₀, h₀, he1, he2, hp⟩ := X.exists_wall_of_radial_lt i j hS.1
      ((hS.isTuple_cylinder).2.2.1 i j 0) (ht s) hh hcol' (hmem _ s _ hq) (hr.trans_le (hεS s))
    obtain ⟨-, -, h⟩ := X.update_mem_smoothing i j hS.1 ((hS.isTuple_cylinder).2.2.1 i j 0) (ht s)
      (mem_boxFamily_linkIntervals (ht s)) hh (fun i' j' ↦ (hε i' j').1 s) (hεS s) hcol' h₀ he1 he2
      ha hr ((mv _ (s, q)).2 (radialCoord k i))
    rw [← hp] at h
    have he := ((StructuredSingularityDatum.exists_mem_iff_of_isSmoothingMap (hS.1 _)).1
      (s, _)).1 ⟨_, h⟩
    have := hinj' _ s hq he (huniq _ _ _ _ h).symm
    exact (congrFun (congrArg Prod.fst this) _).trans (update_self _ _ _)

end CobordismSingularities.StrataSmoothing
