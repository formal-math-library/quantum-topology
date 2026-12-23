/-
Paths in a union of discs and bands.
-/
import Canon.Lemmas.Topology.SimplyConnectedCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finite.Sum
import Mathlib.Topology.UnitInterval

/-!
# Paths in a union of discs and bands

A compact surface may be cut into disjoint discs and disjoint bands whose ends lie on the discs.
With a base point on every disc, each path between base points is then homotopic to a product of the
paths that run through one band, and of their inverses.

## Main results

* `ComplementaryLemmas.FatGraphPaths.forall_path`: a property of homotopy classes of paths between base
  points holds for all of them if it is kept by composition and inversion and holds for the bands.
-/

noncomputable section

open Set Topology unitInterval CategoryTheory FundamentalGroupoid

namespace ComplementaryLemmas.FatGraphPaths

variable {X : Type*} [TopologicalSpace X]

/-- A space that is the union of disjoint discs and of disjoint bands. The end `false` of a band
lies on one disc and the end `true` on one disc, and the band meets the discs in no other points. -/
structure IsFatGraph {V E : Type*} (disc : V → C(I × I, X)) (band : E → C(I × I, X))
    (vertex : E × Bool → V) : Prop where
  disc_injective : ∀ v, Function.Injective (disc v)
  band_injective : ∀ e, Function.Injective (band e)
  cover : (⋃ v, range (disc v)) ∪ (⋃ e, range (band e)) = univ
  disc_disjoint : ∀ v w, v ≠ w → Disjoint (range (disc v)) (range (disc w))
  band_disjoint : ∀ e e', e ≠ e' → Disjoint (range (band e)) (range (band e'))
  mem_disc : ∀ e v p, band e p ∈ range (disc v) ↔ ∃ b, p.1 = cond b 1 0 ∧ vertex (e, b) = v

variable [T2Space X]

/-- Homotopies of the pieces of a finite closed cover that agree where the pieces meet form a
homotopy of the space. -/
theorem exists_glue {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [Finite ι]
    (piece : ι → C(K, X)) (hp : ∀ x, ∃ i p, piece i p = x) (g : ι → C(K × I, X))
    (hg : ∀ i j p q, piece i p = piece j q → ∀ t, g i (p, t) = g j (q, t)) :
    ∃ φ : C(X × I, X), ∀ i p t, φ (piece i p, t) = g i (p, t) := by
  let q : C((Σ _ : ι, K × I), X × I) :=
    ⟨fun a => (piece a.1 a.2.1, a.2.2), continuous_sigma fun i => by fun_prop⟩
  let f : C((Σ _ : ι, K × I), X) := ⟨fun a => g a.1 a.2, continuous_sigma fun i => by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous fun ⟨x, t⟩ => by
    obtain ⟨i, p, h⟩ := hp x
    exact ⟨⟨i, p, t⟩, Prod.ext h rfl⟩
  have hf : Function.FactorsThrough f q := by
    rintro ⟨i, p, t⟩ ⟨j, p', t'⟩ h
    obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
    exact hg i j p p' h t
  exact ⟨hq.lift f hf, fun i p t => DFunLike.congr_fun (hq.lift_comp f hf) ⟨i, p, t⟩⟩

omit [T2Space X] in
/-- A connected set in a finite union of disjoint closed sets lies in one of them. -/
theorem exists_subset_of_iUnion {ι : Type*} [Finite ι] {C : ι → Set X} (hC : ∀ i, IsClosed (C i))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {s : Set X} (hs : IsPreconnected s)
    (hn : s.Nonempty) (h : s ⊆ ⋃ i, C i) : ∃ i, s ⊆ C i := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, ?_⟩
  have hdis : Disjoint (C i) (⋃ j : {j // j ≠ i}, C j) :=
    disjoint_iUnion_right.2 fun j => hd i j j.2.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs (C i) (⋃ j : {j // j ≠ i}, C j) (hC i)
    (isClosed_iUnion_of_finite fun j => hC j) (fun y hy => ?_)
    (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h' => disjoint_left.1 hdis hi (h' hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hy)
  by_cases hji : j = i
  · exact Or.inl (hji ▸ hj)
  · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)

variable {V E : Type*} [Finite V] [Finite E] {disc : V → C(I × I, X)} {band : E → C(I × I, X)}
  {vertex : E × Bool → V}

/-- The stretching of the middle third of an interval over the whole interval. -/
def stretch (s : I) : I := projIcc 0 1 zero_le_one (3 * (s : ℝ) - 1)

theorem continuous_stretch : Continuous stretch :=
  continuous_projIcc.comp (by fun_prop)

theorem stretch_eq_zero {s : I} (h : (s : ℝ) ≤ 1 / 3) : stretch s = 0 :=
  projIcc_of_le_left _ (by linarith)

theorem stretch_eq_one {s : I} (h : 2 / 3 ≤ (s : ℝ)) : stretch s = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- A homotopy that is constant on the discs and pushes the two outer thirds of each band into the
discs. -/
theorem IsFatGraph.exists_push (h : IsFatGraph disc band vertex) :
    ∃ φ : C(X × I, X), (∀ x, φ (x, 0) = x) ∧ (∀ v, ∀ x ∈ range (disc v), ∀ t, φ (x, t) = x) ∧
      ∀ e p, φ (band e p, 1) = band e (stretch p.1, p.2) := by
  have hend : ∀ (b : Bool) t,
      Icc.convexComb (cond b 1 0) (stretch (cond b 1 0)) t = cond b 1 0 := by
    rintro (_ | _) t
    · change Icc.convexComb (0 : I) (stretch 0) t = 0
      rw [stretch_eq_zero (by norm_num), Icc.convexComb_eq]
    · change Icc.convexComb (1 : I) (stretch 1) t = 1
      rw [stretch_eq_one (by norm_num), Icc.convexComb_eq]
  have hc : ∀ e, Continuous fun a : (I × I) × I =>
      band e (Icc.convexComb a.1.1 (stretch a.1.1) a.2, a.1.2) := fun e =>
    (band e).continuous.comp ((Icc.continuous_convexComb_prod.comp
      (continuous_fst.fst.prodMk ((continuous_stretch.comp continuous_fst.fst).prodMk
        continuous_snd))).prodMk continuous_fst.snd)
  have hcov : ∀ x, ∃ (i : V ⊕ E) (p : I × I), Sum.elim disc band i p = x := fun x => by
    rcases h.cover.symm ▸ mem_univ x with hx | hx
    · obtain ⟨v, p, hp⟩ := mem_iUnion.1 hx
      exact ⟨.inl v, p, hp⟩
    · obtain ⟨e, p, hp⟩ := mem_iUnion.1 hx
      exact ⟨.inr e, p, hp⟩
  have key : ∀ e v p q, disc v p = band e q → ∀ t,
      disc v p = band e (Icc.convexComb q.1 (stretch q.1) t, q.2) := fun e v p q hpq t => by
    obtain ⟨b, hb, -⟩ := (h.mem_disc e v q).1 ⟨p, hpq⟩
    rw [hb, hend, ← hb]
    exact hpq
  obtain ⟨φ, hφ⟩ := exists_glue (Sum.elim disc band) hcov
    (Sum.elim (fun v => (disc v).comp ContinuousMap.fst) fun e => ⟨_, hc e⟩) (by
      rintro (v | e) (w | e') p q hpq t
      · exact hpq
      · exact key e' v p q hpq t
      · exact (key e w q p hpq.symm t).symm
      · by_cases he : e = e'
        · subst he
          rw [h.band_injective e hpq]
        · exact (disjoint_left.1 (h.band_disjoint e e' he) ⟨p, rfl⟩ ⟨q, hpq.symm⟩).elim)
  have hdisc : ∀ v, ∀ x ∈ range (disc v), ∀ t, φ (x, t) = x := by
    rintro v _ ⟨p, rfl⟩ t
    exact hφ (.inl v) p t
  have hband : ∀ e p t, φ (band e p, t) =
      band e (Icc.convexComb p.1 (stretch p.1) t, p.2) := fun e => hφ (.inr e)
  refine ⟨φ, fun x => ?_, hdisc, fun e p => by rw [hband, Icc.convexComb_one]⟩
  obtain ⟨v | e, p, rfl⟩ := hcov x
  · exact hdisc v _ ⟨p, rfl⟩ 0
  · exact (hband e p 0).trans (by rw [Icc.convexComb_zero]; rfl)

omit [T2Space X] [Finite V] [Finite E] in
/-- The ends of a band lie on the discs. -/
theorem IsFatGraph.band_end_mem (h : IsFatGraph disc band vertex) (e : E) (b : Bool) (u : I) :
    band e (cond b 1 0, u) ∈ range (disc (vertex (e, b))) :=
  (h.mem_disc e _ _).2 ⟨b, rfl, rfl⟩

omit [T2Space X] in
/-- A property of the classes of paths depends only on the values of the paths. -/
theorem congr_path {Q : MorphismProperty (FundamentalGroupoid X)} {x y x' y' : X} {γ : Path x y}
    {γ' : Path x' y'} (h : ∀ t, γ t = γ' t) (hq : Q (fromPath (.mk γ))) :
    Q (fromPath (.mk γ')) := by
  obtain rfl : x = x' := γ.source.symm.trans ((h 0).trans γ'.source)
  obtain rfl : y = y' := γ.target.symm.trans ((h 1).trans γ'.target)
  obtain rfl : γ = γ' := Path.ext (funext h)
  exact hq

omit [T2Space X] in
/-- A property that is kept by composition holds for a path if it holds for its parts between the
neighbouring points of a subdivision. -/
theorem of_subdivision {Q : MorphismProperty (FundamentalGroupoid X)}
    (hQ : ∀ {x y z : FundamentalGroupoid X} (f : x ⟶ y) (g : y ⟶ z), Q f → Q g → Q (f ≫ g))
    {x y : X} (γ : Path x y) {τ : ℕ → I} (h0 : τ 0 = 0) {m : ℕ} (hm : ∀ n ≥ m, τ n = 1)
    (h : ∀ k, Q (fromPath (.mk (γ.subpath (τ k) (τ (k + 1)))))) : Q (fromPath (.mk γ)) := by
  have hk : ∀ k, Q (fromPath (.mk (γ.subpath 0 (τ (k + 1))))) := fun k => by
    induction k with
    | zero => exact h0 ▸ h 0
    | succ k ih =>
      have e : fromPath (.mk (γ.subpath 0 (τ (k + 1 + 1)))) =
          fromPath (.mk (γ.subpath 0 (τ (k + 1)))) ≫
            fromPath (.mk (γ.subpath (τ (k + 1)) (τ (k + 1 + 1)))) :=
        Quotient.sound ⟨(Path.Homotopy.subpathTransSubpath γ _ _ _).symm⟩
      rw [e]
      exact hQ _ _ ih (h _)
  have := hk m
  rw [hm _ m.le_succ] at this
  exact congr_path (fun t => by simp) this

/-- A property of homotopy classes of paths that is kept by composition, and holds for the paths in
one disc and for the paths in one band, holds for all paths between points of the discs. -/
theorem IsFatGraph.forall_path_of_piece (h : IsFatGraph disc band vertex)
    {Q : MorphismProperty (FundamentalGroupoid X)}
    (hQ : ∀ {x y z : FundamentalGroupoid X} (f : x ⟶ y) (g : y ⟶ z), Q f → Q g → Q (f ≫ g))
    (hdisc : ∀ v {x y : X} (p : Path x y), range p ⊆ range (disc v) → Q (fromPath (.mk p)))
    (hband : ∀ e {x y : X} (p : Path x y), range p ⊆ range (band e) → Q (fromPath (.mk p)))
    {x y : X} (hx : ∃ v, x ∈ range (disc v)) (hy : ∃ v, y ∈ range (disc v)) (γ : Path x y) :
    Q (fromPath (.mk γ)) := by
  obtain ⟨φ, h0, hd, hb⟩ := h.exists_push
  obtain ⟨v, hx⟩ := hx
  obtain ⟨w, hy⟩ := hy
  let ψ : Path x y :=
    { toFun t := φ (γ t, 1)
      source' := by rw [γ.source, hd v x hx]
      target' := by rw [γ.target, hd w y hy] }
  have e : fromPath (.mk γ) = fromPath (.mk ψ) := Quotient.sound
    ⟨{  toFun a := φ (γ a.2, a.1)
        map_zero_left t := h0 _
        map_one_left t := rfl
        prop' t s hs := by
          rcases hs with rfl | rfl
          · exact (congrArg (fun z => φ (z, t)) γ.source).trans
              ((hd v x hx t).trans γ.source.symm)
          · exact (congrArg (fun z => φ (z, t)) γ.target).trans
              ((hd w y hy t).trans γ.target.symm) }⟩
  rw [e]
  have hcd : ∀ v, IsClosed (range (disc v)) := fun v =>
    (isCompact_range (disc v).continuous).isClosed
  have hcb : ∀ e, IsClosed (range (band e)) := fun e =>
    (isCompact_range (band e).continuous).isClosed
  let M : Set (I × I) := (fun p => (p.1 : ℝ)) ⁻¹' Icc (1 / 3) (2 / 3)
  have hM : IsClosed M := isClosed_Icc.preimage (by fun_prop)
  let U : Bool → Set I := fun i =>
    γ ⁻¹' (cond i (⋃ e, band e '' M) (⋃ v, range (disc v)))ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i => by
    refine IsClosed.isOpen_compl (self := ?_) |>.preimage γ.continuous
    cases i
    · exact isClosed_iUnion_of_finite hcd
    · exact isClosed_iUnion_of_finite fun e => (hM.isCompact.image (band e).continuous).isClosed
  have hcov : univ ⊆ ⋃ i, U i := fun t _ => by
    by_contra ht
    simp only [mem_iUnion, not_exists, U, mem_preimage, mem_compl_iff, not_not] at ht
    obtain ⟨v, hv⟩ := mem_iUnion.1 (ht false)
    obtain ⟨e, p, hp, he⟩ := mem_iUnion.1 (ht true)
    obtain ⟨b, hb, -⟩ := (h.mem_disc e v p).1 (he ▸ hv)
    obtain ⟨h1, h2⟩ := hp
    cases b <;> simp only [hb, cond_false, cond_true, Icc.coe_zero, Icc.coe_one] at h1 h2 <;>
      linarith
  obtain ⟨τ, hτ0, hτm, ⟨m, hτ1⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hU hcov
  refine of_subdivision hQ ψ hτ0 hτ1 fun k => ?_
  obtain ⟨i, hi⟩ := hτ k
  have hr : range (ψ.subpath (τ k) (τ (k + 1))) = ψ '' Icc (τ k) (τ (k + 1)) :=
    ψ.range_subpath_of_le _ _ (hτm (Nat.le_succ k))
  have hc : IsPreconnected (range (ψ.subpath (τ k) (τ (k + 1)))) :=
    isPreconnected_range (ψ.subpath _ _).continuous
  cases i
  · obtain ⟨e, he⟩ := exists_subset_of_iUnion hcb h.band_disjoint hc (range_nonempty _) (by
      rw [hr]
      rintro _ ⟨s, hs, rfl⟩
      have hs' : γ s ∉ ⋃ v, range (disc v) := hi hs
      obtain ⟨e, p, hp⟩ := mem_iUnion.1 ((h.cover.symm ▸ mem_univ (γ s)).resolve_left hs')
      exact mem_iUnion.2 ⟨e, _, ((congrArg (fun z => φ (z, 1)) hp).symm.trans (hb e p)).symm⟩)
    exact hband e _ he
  · obtain ⟨v, hv⟩ := exists_subset_of_iUnion hcd h.disc_disjoint hc (range_nonempty _) (by
      rw [hr]
      rintro _ ⟨s, hs, rfl⟩
      have hs' : γ s ∉ ⋃ e, band e '' M := hi hs
      rcases h.cover.symm ▸ mem_univ (γ s) with hv | he
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hv
        exact mem_iUnion.2 ⟨v, (hd v _ hv 1).symm ▸ hv⟩
      · obtain ⟨e, p, hp⟩ := mem_iUnion.1 he
        have hψ : ψ s = band e (stretch p.1, p.2) :=
          (congrArg (fun z => φ (z, 1)) hp).symm.trans (hb e p)
        rw [hψ]
        by_cases h1 : (p.1 : ℝ) ≤ 1 / 3
        · rw [stretch_eq_zero h1]
          exact mem_iUnion.2 ⟨_, h.band_end_mem e false p.2⟩
        · rw [stretch_eq_one (not_lt.1 fun h2 =>
            hs' (mem_iUnion.2 ⟨e, p, ⟨(not_le.1 h1).le, h2.le⟩, hp⟩))]
          exact mem_iUnion.2 ⟨_, h.band_end_mem e true p.2⟩)
    exact hdisc v _ hv

/-- Two paths in one disc or in one band with the same ends are homotopic. -/
theorem eq_of_range_subset {j : C(I × I, X)} (hj : Function.Injective j) {x y : X} {p q : Path x y}
    (hp : range p ⊆ range j) (hq : range q ⊆ range j) : fromPath (.mk p) = fromPath (.mk q) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := ((j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph).symm.contractibleSpace
  have hs : IsSimplyConnected (range j) := SimplyConnectedSpace.ofContractible _
  exact Quotient.sound (hs.homotopic_of_mem p q (fun t => hp ⟨t, rfl⟩) fun t => hq ⟨t, rfl⟩)

/-- The line that runs through a band at the height `m`. -/
def core (band : E → C(I × I, X)) (e : E) (m : I) : Path (band e (0, m)) (band e (1, m)) where
  toFun s := band e (s, m)
  source' := rfl
  target' := rfl

/-- A path from the base point of a disc to a point `x` that stays in the disc, or that runs in the
disc to the beginning of a band and then stays in the band. -/
def IsApproach (disc : V → C(I × I, X)) (band : E → C(I × I, X)) (vertex : E × Bool → V) {b : V → X}
    (m : I) (v : V) {x : X} (g : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk x) : Prop :=
  (∃ p : Path (b v) x, range p ⊆ range (disc v) ∧ g = fromPath (.mk p)) ∨
    ∃ e, vertex (e, false) = v ∧ ∃ (p : Path (b v) (band e (0, m))) (q : Path (band e (0, m)) x),
      range p ⊆ range (disc v) ∧ range q ⊆ range (band e) ∧
        g = fromPath (.mk p) ≫ fromPath (.mk q)

section Groupoid

variable {b : V → X} {m : I}
  {R : ∀ v w, (FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk (b w)) → Prop}
  (h : IsFatGraph disc band vertex) (hid : ∀ v, R v v (𝟙 _))
  (hcomp : ∀ u v w f g, R u v f → R v w g → R u w (f ≫ g)) (hinv : ∀ v w f, R v w f → R w v (inv f))
  (hband : ∀ e, ∃ (p : Path (b (vertex (e, false))) (band e (0, m)))
    (q : Path (band e (1, m)) (b (vertex (e, true)))),
      range p ⊆ range (disc (vertex (e, false))) ∧ range q ⊆ range (disc (vertex (e, true))) ∧
        R _ _ (fromPath (.mk p) ≫ fromPath (.mk (core band e m)) ≫ fromPath (.mk q)))

omit [Finite V] [Finite E] in
include h hid hband in
/-- Two ways to a point differ by a path of the kind considered, if the second one stays in a disc.
-/
theorem of_approach_of_disc {v w : V} {x : X}
    {g : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk x}
    (hg : IsApproach disc band vertex m v g) {p : Path (b w) x} (hp : range p ⊆ range (disc w)) :
    R v w (g ≫ inv (fromPath (.mk p))) := by
  have hx : x ∈ range (disc w) := hp ⟨1, p.target⟩
  rcases hg with ⟨q, hq, rfl⟩ | ⟨e, rfl, q, r, hq, hr, rfl⟩
  · obtain rfl : v = w := by_contra fun hvw =>
      disjoint_left.1 (h.disc_disjoint v w hvw) (hq ⟨1, q.target⟩) hx
    rw [eq_of_range_subset (h.disc_injective v) hq hp, IsIso.hom_inv_id]
    exact hid v
  · obtain ⟨⟨s, u⟩, rfl⟩ : x ∈ range (band e) := hr ⟨1, r.target⟩
    obtain ⟨β, rfl, rfl⟩ := (h.mem_disc e w (s, u)).1 hx
    let t : Path (band e (cond β 1 0, m)) (band e (cond β 1 0, u)) :=
      { toFun z := band e (cond β 1 0, Icc.convexComb m u z)
        continuous_toFun := (band e).continuous.comp
          (continuous_const.prodMk (Icc.continuous_convexComb m u))
        source' := by rw [Icc.convexComb_zero]
        target' := by rw [Icc.convexComb_one] }
    have ht : range t ⊆ range (band e) := range_subset_iff.2 fun z => ⟨_, rfl⟩
    have ht' : range t ⊆ range (disc (vertex (e, β))) :=
      range_subset_iff.2 fun z => h.band_end_mem e β _
    cases β
    · have hr' : fromPath (.mk r) = fromPath (.mk t) :=
        eq_of_range_subset (h.band_injective e) hr ht
      have hqt : fromPath (.mk (q.trans t)) = fromPath (.mk p) :=
        eq_of_range_subset (h.disc_injective _) (Path.trans_range q t ▸ union_subset hq ht') hp
      rw [hr', ← hqt]
      change R _ _ (fromPath (.mk (q.trans t)) ≫ inv (fromPath (.mk (q.trans t))))
      rw [IsIso.hom_inv_id]
      exact hid _
    · have hr' : fromPath (.mk r) = fromPath (.mk ((core band e m).trans t)) :=
        eq_of_range_subset (h.band_injective e) hr (Path.trans_range (core band e m) t ▸
          union_subset (range_subset_iff.2 fun z => ⟨_, rfl⟩) ht)
      obtain ⟨q', t', hq', ht'', hR⟩ := hband e
      have hqq : fromPath (.mk q') = fromPath (.mk q) :=
        eq_of_range_subset (h.disc_injective _) hq' hq
      have htt : fromPath (.mk t') = fromPath (.mk (t.trans p.symm)) :=
        eq_of_range_subset (h.disc_injective _) ht'' (Path.trans_range t p.symm ▸
          union_subset ht' (p.symm_range ▸ hp))
      have hi : fromPath (.mk (t.trans p.symm)) = fromPath (.mk t) ≫ inv (fromPath (.mk p)) := by
        rw [← Groupoid.inv_eq_inv]
        rfl
      have hc : fromPath (.mk ((core band e m).trans t)) =
          fromPath (.mk (core band e m)) ≫ fromPath (.mk t) := rfl
      rw [hqq, htt, hi] at hR
      rw [hr', hc]
      simpa only [Category.assoc] using hR

omit [Finite V] [Finite E] in
include h hid hinv hband in
/-- Two ways to a point differ by a path of the kind considered. -/
theorem of_approach {v w : V} {x : X} {g : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk x}
    {g' : FundamentalGroupoid.mk (b w) ⟶ FundamentalGroupoid.mk x}
    (hg : IsApproach disc band vertex m v g) (hg' : IsApproach disc band vertex m w g') :
    R v w (g ≫ inv g') := by
  have hg₀ := hg
  have hg₁ := hg'
  rcases hg with ⟨p, hp, rfl⟩ | ⟨e, rfl, p, q, hp, hq, rfl⟩
  · have := hinv _ _ _ (of_approach_of_disc h hid hband hg₁ hp)
    rwa [IsIso.inv_comp, IsIso.inv_inv] at this
  · rcases hg' with ⟨p', hp', rfl⟩ | ⟨e', rfl, p', q', hp', hq', rfl⟩
    · exact of_approach_of_disc h hid hband hg₀ hp'
    · obtain rfl : e = e' := by_contra fun he =>
        disjoint_left.1 (h.band_disjoint e e' he) (hq ⟨1, q.target⟩) (hq' ⟨1, q'.target⟩)
      rw [eq_of_range_subset (h.disc_injective _) hp hp',
        eq_of_range_subset (h.band_injective _) hq hq', IsIso.hom_inv_id]
      exact hid _

include h hid hcomp hinv hband in
/-- **The bands generate.** A property of homotopy classes of paths between the base points of the
discs holds for all of them, if it is kept by composition and inversion and holds for one path
through each band. -/
theorem forall_path (hb : ∀ v, b v ∈ range (disc v)) (v w : V)
    (f : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk (b w)) : R v w f := by
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hpath : ∀ (j : C(I × I, X)) {x y : X}, x ∈ range j → y ∈ range j →
      ∃ p : Path x y, range p ⊆ range j := fun j x y hx hy => by
    obtain ⟨p, hp⟩ := (isPathConnected_range j.continuous).joinedIn x hx y hy
    exact ⟨p, range_subset_iff.2 hp⟩
  let Q : MorphismProperty (FundamentalGroupoid X) := fun x y f => ∀ v w
    (g : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk x.as)
    (g' : FundamentalGroupoid.mk (b w) ⟶ FundamentalGroupoid.mk y.as),
      IsApproach disc band vertex m v g → IsApproach disc band vertex m w g' →
        R v w (g ≫ f ≫ inv g')
  have hstep : ∀ {x y : X} (f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) {u : V}
      (k : FundamentalGroupoid.mk (b u) ⟶ FundamentalGroupoid.mk x),
      IsApproach disc band vertex m u k → IsApproach disc band vertex m u (k ≫ f) → Q f :=
    fun f u k hk hkf v w g g' hg hg' => by
      have := hcomp _ _ _ _ _ (of_approach h hid hinv hband hg hk)
        (of_approach h hid hinv hband hkf hg')
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using this
  have hbd : ∀ e, ∃ p : Path (b (vertex (e, false))) (band e (0, m)),
      range p ⊆ range (disc (vertex (e, false))) := fun e =>
    hpath _ (hb _) (h.band_end_mem e false m)
  have happ : ∀ x : X, ∃ (v : V) (g : FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk x),
      IsApproach disc band vertex m v g := fun x => by
    rcases h.cover.symm ▸ mem_univ x with hx | hx
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp⟩ := hpath _ (hb v) hv
      exact ⟨v, _, .inl ⟨p, hp, rfl⟩⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp⟩ := hbd e
      obtain ⟨q, hq⟩ := hpath _ ⟨(0, m), rfl⟩ he
      exact ⟨_, _, .inr ⟨e, rfl, p, q, hp, hq, rfl⟩⟩
  have hQ : Q f := by
    induction f using Quotient.ind with | _ γ
    refine h.forall_path_of_piece (Q := Q) (fun {x y z} f f' hf hf' v w g g' hg hg' => ?_)
      (fun v x y f hf => ?_) (fun e x y f hf => ?_) ⟨v, hb v⟩ ⟨w, hb w⟩ γ
    · obtain ⟨u, k, hk⟩ := happ y.as
      have := hcomp _ _ _ _ _ (hf _ _ g k hg hk) (hf' _ _ k g' hk hg')
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using this
    · obtain ⟨p, hp⟩ := hpath _ (hb v) (hf ⟨0, f.source⟩)
      exact hstep _ (fromPath (.mk p)) (.inl ⟨p, hp, rfl⟩)
        (.inl ⟨p.trans f, Path.trans_range p f ▸ union_subset hp hf, rfl⟩)
    · obtain ⟨p, hp⟩ := hbd e
      obtain ⟨q, hq⟩ := hpath _ ⟨(0, m), rfl⟩ (hf ⟨0, f.source⟩)
      exact hstep _ (fromPath (.mk p) ≫ fromPath (.mk q)) (.inr ⟨e, rfl, p, q, hp, hq, rfl⟩)
        (.inr ⟨e, rfl, p, q.trans f, hp, Path.trans_range q f ▸ union_subset hq hf,
          Category.assoc _ _ _⟩)
  have hr : ∀ v, IsApproach disc band vertex m v (𝟙 (FundamentalGroupoid.mk (b v))) := fun v =>
    .inl ⟨Path.refl _, range_subset_iff.2 fun _ => hb v, rfl⟩
  simpa only [Category.id_comp, IsIso.inv_id, Category.comp_id] using hQ v w _ _ (hr v) (hr w)

end Groupoid

end ComplementaryLemmas.FatGraphPaths
