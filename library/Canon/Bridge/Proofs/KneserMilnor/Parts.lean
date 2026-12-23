/-
The non-planar parts which smooth spheres leave in a compact side are boundedly many.
-/
import Canon.Bridge.Proofs.KneserMilnor.GaugeInvariant
import Canon.Bridge.Proofs.KneserMilnor.PieceCount
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold3.SphereBicollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Parts left by smooth spheres in a compact side

Disjoint collared spheres, smooth near their shells, in the open part of a compact side cut the
side into parts.  A part either reaches the edge, which has finitely many connected pieces, or has
a double cover, of which there are boundedly many by `KneserMilnor.ncard_not_isTwoTrivial_le`, or
is a good piece of a sphere system, made from the heights in the collars, when it is not planar.

* `KneserMilnor.isTwoTrivial_of_homeomorph`.
* `KneserMilnor.exists_bound_parts`: the bound.
-/

open Set Filter Function Metric Topology Geometry
open scoped Manifold ContDiff

noncomputable section

universe u

namespace KneserMilnor

/-- The round two-sphere. -/
private abbrev Sph : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

/-- Two-triviality passes to homeomorphic sets. -/
theorem isTwoTrivial_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Set X} {Q : Set Y} (e : P ≃ₜ Q) (hQ : IsTwoTrivial Q) : IsTwoTrivial P := fun x => by
  have := hQ (e x)
  refine ⟨fun u v => MonoidHom.ext fun p => ?_⟩
  let b : C(Q, P) := ⟨e.symm, e.symm.continuous⟩
  have huv : u.comp (FundamentalGroup.mapOfEq b (e.symm_apply_apply x)) =
      v.comp (FundamentalGroup.mapOfEq b (e.symm_apply_apply x)) := Subsingleton.elim _ _
  have hp : FundamentalGroup.mapOfEq b (e.symm_apply_apply x)
      (FundamentalGroup.map ⟨e, e.continuous⟩ x p) = p := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction p using Quotient.ind with
    | _ γ =>
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => e.symm_apply_apply (γ t)))
  have h := DFunLike.congr_fun huv (FundamentalGroup.map ⟨e, e.continuous⟩ x p)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hp] at h
  exact h

/-- A component of a closed set is closed. -/
private theorem isClosed_component {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.1 ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (hF.closure_subset_iff.2 (connectedComponentIn_subset _ _))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A smooth function which is negative on `(-1, 1)`, has simple zeros at its ends and is one from
distance two on. -/
private theorem exists_profile : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ t, (η t < 0 ↔ |t| < 1) ∧ (η t = 0 ↔ |t| = 1) ∧ (2 ≤ |t| → η t = 1)) ∧
    ∀ t, |t| = 1 → deriv η t ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  refine ⟨fun t => φ t * (t ^ 2 - 1) + (1 - φ t), ?_, fun t => ?_, fun t ht => ?_⟩
  · exact (φ.contDiff.mul ((contDiff_id.pow 2).sub contDiff_const)).add
      (contDiff_const.sub φ.contDiff)
  · have hin : |t| ≤ 3 / 2 → φ t = 1 := fun h =>
      φ.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using h)
    have hout : 2 ≤ |t| → φ t = 0 := fun h =>
      φ.zero_of_le_dist (by simpa [Real.dist_eq] using h)
    have h0 := φ.nonneg (x := t)
    have h1 := φ.le_one (x := t)
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    by_cases hle : |t| ≤ 3 / 2
    · simp only [hin hle, one_mul, sub_self, add_zero]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => by linarith⟩
      · nlinarith [abs_nonneg t]
      · nlinarith [abs_nonneg t]
      · nlinarith [abs_nonneg t]
      · rw [hsq, h]; norm_num
    · rw [not_le] at hle
      have hpos : 0 < φ t * (t ^ 2 - 1) + (1 - φ t) := by
        have : 1 < t ^ 2 - 1 + 1 := by nlinarith [abs_nonneg t]
        rcases eq_or_lt_of_le h0 with h | h
        · rw [← h]; norm_num
        · have : 0 < t ^ 2 - 1 := by linarith
          nlinarith
      refine ⟨⟨fun h => absurd h (not_lt.2 hpos.le), fun h => by linarith⟩,
        ⟨fun h => absurd h hpos.ne', fun h => by linarith⟩, fun h => ?_⟩
      show φ t * (t ^ 2 - 1) + (1 - φ t) = 1
      rw [hout h]; ring
  · have heq : (fun s => φ s * (s ^ 2 - 1) + (1 - φ s)) =ᶠ[𝓝 t] fun s => s ^ 2 - 1 := by
      have : ∀ᶠ s in 𝓝 t, |s| ≤ 3 / 2 :=
        continuous_abs.continuousAt.eventually (Iic_mem_nhds (by rw [ht]; norm_num))
      filter_upwards [this] with s hs
      rw [φ.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using hs)]
      ring
    rw [heq.deriv_eq]
    have : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).sub_const (1 : ℝ)
    rw [this.deriv]
    intro h
    rw [show t = 0 by linarith, abs_zero] at ht
    exact zero_ne_one ht

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A connected smooth collar sphere is a sphere. -/
private theorem isPreconnected_sphere_univ : IsPreconnected (univ : Set Sph) := by
  have : PreconnectedSpace Sph := Subtype.preconnectedSpace <| isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 1
  exact isPreconnected_univ

omit [IsManifold (𝓡 3) ∞ N] in
/-- The heights in disjoint collars which are smooth near the shells give a sphere system, whose
side is the complement of the middle parts and whose spheres bound these parts. -/
theorem exists_system [T2Space N] {ι : Type*} [Finite ι] {c : ι → Sph × ℝ → N}
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hdisj : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hsm : ∀ i p, |p.2| ≤ 2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c i) p) :
    ∃ h : N → ℝ, IsSphereSystem h ∧ {y | 0 ≤ h y} = cutComplement c ∧
      {y | h y = 0} = ⋃ k : ι × Bool, range fun a => c k.1 (a, if k.2 then (1 : ℝ) else -1) := by
  classical
  have hcomp : CompactSpace Sph := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨η, hη, hηv, hηd⟩ := exists_profile
  let h : N → ℝ := fun y =>
    if e : ∃ p : ι × Sph × ℝ, c p.1 p.2 = y then η e.choose.2.2 else 1
  have hhc : ∀ i p, h (c i p) = η p.2 := fun i p => by
    have e : ∃ q : ι × Sph × ℝ, c q.1 q.2 = c i p := ⟨(i, p), rfl⟩
    have hi : e.choose.1 = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨_, rfl⟩ ⟨p, e.choose_spec.symm⟩
    have hspec := e.choose_spec
    rw [hi] at hspec
    simp only [h, dif_pos e, (hc i).injective hspec]
  set K : Set N := ⋃ i, c i '' (univ ×ˢ Icc (-2) 2)
  have hK : IsClosed K := (isCompact_iUnion fun i =>
    (isCompact_univ.prod isCompact_Icc).image (hc i).continuous).isClosed
  have hone : ∀ y ∉ K, h y = 1 := by
    intro y hy
    by_cases e : ∃ p : ι × Sph × ℝ, c p.1 p.2 = y
    · obtain ⟨⟨i, p⟩, rfl⟩ := e
      rw [hhc]
      refine (hηv _).2.2 (le_of_not_ge fun hle => hy (mem_iUnion.2 ⟨i, p, ?_, rfl⟩))
      exact ⟨mem_univ _, abs_le.1 hle⟩
    · simp only [h, dif_neg e]
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      refine (hsm i p (abs_le.2 hp.2)).contMDiffAt_comp_iff_o.1 ?_
      rw [show h ∘ c i = η ∘ Prod.snd from funext fun q => hhc i q]
      exact hη.contMDiff.contMDiffAt.comp p contMDiff_snd.contMDiffAt
    · exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hy) fun z hz => hone z hz)
  have hzero : {y | h y = 0} = ⋃ k : ι × Bool,
      range fun a => c k.1 (a, if k.2 then (1 : ℝ) else -1) := by
    ext y
    constructor
    · intro (hy : h y = 0)
      have hyK : y ∈ K := by
        by_contra hn
        rw [hone y hn] at hy
        exact one_ne_zero hy
      obtain ⟨i, ⟨a, t⟩, -, rfl⟩ := mem_iUnion.1 hyK
      rw [hhc] at hy
      rcases eq_or_eq_neg_of_abs_eq ((hηv _).2.1.1 hy) with rfl | rfl
      · exact mem_iUnion.2 ⟨(i, true), a, rfl⟩
      · exact mem_iUnion.2 ⟨(i, false), a, rfl⟩
    · rintro hy
      obtain ⟨⟨i, s⟩, a, rfl⟩ := mem_iUnion.1 hy
      show h (c i _) = 0
      rw [hhc]
      exact (hηv _).2.1.2 (by cases s <;> simp)
  have hlev : ∀ (i : ι) (t : ℝ), IsCompact (range fun a : Sph => c i (a, t)) := fun i t =>
    isCompact_range ((hc i).continuous.comp (Continuous.prodMk_left t))
  refine ⟨h, ⟨hsmooth, fun y hy hd => ?_, ?_, fun y hy => ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨i, s⟩, a, rfl⟩ := mem_iUnion.1 (hzero.subset hy)
    dsimp only at hd
    set t : ℝ := if s then (1 : ℝ) else -1
    have habs : |t| = 1 := by cases s <;> simp [t]
    have hloc := hsm i (a, t) (by rw [habs]; norm_num)
    have hcomp := mfderiv_comp (a, t) ((hsmooth _).mdifferentiableAt (by simp))
      (hloc.mdifferentiableAt (by simp)) (g := h) (f := c i)
    rw [hd, ContinuousLinearMap.zero_comp] at hcomp
    have hfd := ((hη.contMDiff.contMDiffAt (x := t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (a, t) (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (a, t))
    have heq : h ∘ c i = η ∘ Prod.snd := funext fun q => hhc i q
    rw [heq, hfd.mfderiv] at hcomp
    have h1 := DFunLike.congr_fun hcomp ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    refine hηd t habs ?_
    rw [mfderiv_eq_fderiv] at h1
    rw [← fderiv_apply_one_eq_deriv]
    exact h1
  · rw [hzero]
    exact isCompact_iUnion fun k => hlev _ _
  · obtain ⟨⟨i, s⟩, a, rfl⟩ := mem_iUnion.1 (hzero.subset hy)
    dsimp only
    set t : ℝ := if s then (1 : ℝ) else -1
    have hemb : IsEmbedding fun b : Sph => c i (b, t) :=
      (hc i).isEmbedding.comp (isEmbedding_prodMkLeft t)
    have hcomp : connectedComponentIn {z | h z = 0} (c i (a, t)) = range fun b => c i (b, t) := by
      refine Subset.antisymm ?_ ?_
      · let rest : Set N := ⋃ k ∈ {k : ι × Bool | k ≠ (i, s)},
          range fun b => c k.1 (b, if k.2 then (1 : ℝ) else -1)
        have hrest : IsClosed rest :=
          (toFinite {k : ι × Bool | k ≠ (i, s)}).isClosed_biUnion fun k _ =>
            (hlev _ _).isClosed
        have hsub : connectedComponentIn {z | h z = 0} (c i (a, t)) ⊆
            (range fun b => c i (b, t)) ∪ rest := fun z hz => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hzero.subset (connectedComponentIn_subset _ _ hz))
          by_cases hks : k = (i, s)
          · subst hks; exact .inl hk
          · exact .inr (mem_biUnion hks hk)
        have hapart : ∀ z, z ∈ range (fun b => c i (b, t)) → z ∉ rest := by
          rintro _ ⟨b', rfl⟩ hz2
          obtain ⟨⟨j, s'⟩, hne, b, hb⟩ := mem_iUnion₂.1 hz2
          have hij : j = i := by
            by_contra hne'
            exact Set.disjoint_left.1 (hdisj hne') ⟨_, rfl⟩ ⟨_, hb.symm⟩
          subst hij
          have := congrArg Prod.snd ((hc j).injective hb)
          cases s <;> cases s' <;> simp [t] at this hne <;> norm_num at this
        rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
          _ rest (hlev i t).isClosed hrest hsub
          (Set.eq_empty_of_forall_notMem fun z hz => hapart z hz.2.1 hz.2.2) with h' | h'
        · exact h'
        · exact absurd (h' (mem_connectedComponentIn hy)) (hapart _ ⟨a, rfl⟩)
      · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨a, rfl⟩ fun z hz => ?_
        · rw [← image_univ]
          exact isPreconnected_sphere_univ.image _ hemb.continuous.continuousOn
        · exact hzero.superset (mem_iUnion.2 ⟨(i, s), hz⟩)
    rw [hcomp]
    exact ⟨hemb.toHomeomorph.symm⟩
  · ext y
    constructor
    · intro (hy : 0 ≤ h y) i
      rintro ⟨p, hp, rfl⟩
      rw [hhc] at hy
      exact not_lt.2 hy ((hηv _).1.2 (abs_lt.2 hp.2))
    · intro hy
      show 0 ≤ h y
      by_contra hlt
      rw [not_le] at hlt
      have hyK : y ∈ K := by
        by_contra hn
        rw [hone y hn] at hlt
        linarith
      obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hyK
      rw [hhc] at hlt
      exact hy i ⟨p, ⟨mem_univ _, abs_lt.1 ((hηv _).1.1 hlt)⟩, rfl⟩
  · exact hzero

/-- The edge of a compact side is covered by finitely many connected subsets of it. -/
private theorem exists_edge_cover [T2Space N] [SigmaCompactSpace N] {g : N → ℝ}
    (hg : Canon.Chartwise.IsCompactSide g) :
    ∃ D : Finset (Set N), (∀ V ∈ D, IsPreconnected V ∧ V ⊆ {x | g x = 0}) ∧
      {x | g x = 0} ⊆ ⋃ V ∈ D, V := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ε, r, c, -, hc, hr, hrc, hmid⟩ := hg.exists_slab_retraction
  have hW : ∀ x : {x | g x = 0}, ∃ W : Set N, IsOpen W ∧ (x : N) ∈ W ∧ IsPreconnected W ∧
      W ⊆ range c := fun x => by
    refine ⟨connectedComponentIn (range c) x, hc.isOpen_range.connectedComponentIn,
      mem_connectedComponentIn ⟨_, hmid x⟩, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _⟩
  choose W hWo hxW hWc hWr using hW
  obtain ⟨t, ht⟩ := hg.isCompact_zeros.elim_finite_subcover W hWo
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW _⟩
  refine ⟨t.image fun x => r '' W x, fun V hV => ?_, fun x hx => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨(hWc z).image _ (hr.continuousOn.mono (hWr z)), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨s, u⟩, rfl⟩ := hWr z hy
    rw [(hrc s u).1]
    exact s.2
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion₂.2 ⟨_, Finset.mem_image.2 ⟨z, hz, rfl⟩, x, hxz, ?_⟩
    have := (hrc ⟨x, hx⟩ ⟨0, by norm_num⟩).1
    rwa [hmid] at this

/-- **Parts left by smooth spheres.**  When the good pieces of sphere systems inside a mesh around
a compact side are boundedly many, so are the parts left in the side, not planar or reaching its
edge, by disjoint collared spheres in the open side which are smooth near their shells. -/
theorem exists_bound_parts [T2Space N] [SigmaCompactSpace N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : SimplicialComplex ℝ E) (φ : E → N) {g : N → ℝ}
    (hg : Canon.Chartwise.IsCompactSide g) (hgK : {x | 0 ≤ g x} ⊆ interior (φ '' K.space))
    {Bc : ℕ} (hcore : ∀ h : N → ℝ, IsSphereSystem h → {x | h x = 0} ⊆ interior (φ '' K.space) →
      (goodPieces K φ h).encard ≤ Bc) :
    ∃ b : ℕ, ∀ (m : ℕ) (c : Fin m → Sph × ℝ → N), (∀ i, IsOpenEmbedding (c i)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (∀ i, range (c i) ⊆ {x | 0 < g x}) →
      (∀ i p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c i) p) →
      ∀ (n : ℕ) (C : Fin n → Set N), Injective C →
        (∀ k, (¬IsPlanar (C k) ∨ ∃ y ∈ C k, g y = 0) ∧ ∃ x ∈ cutComplement c ∩ {x | 0 ≤ g x},
          C k = connectedComponentIn (cutComplement c ∩ {x | 0 ≤ g x}) x) → n ≤ b := by
  classical
  obtain ⟨cs, -⟩ := hg.exists_sideManifold
  let := cs
  have : CompactSpace {x // 0 ≤ g x} := isCompact_iff_compactSpace.1 hg.isCompact
  have : LocallyPathConnectedSpace {x // 0 ≤ g x} := hg.locallyPathConnectedSpace
  obtain ⟨κ, hκ, T, hT⟩ := exists_gaugeInvariant
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) {x // 0 ≤ g x})
    (Multiplicative (ZMod 2))
  obtain ⟨D, hD, hDcov⟩ := exists_edge_cover hg
  refine ⟨Bc + Nat.card κ + D.card, fun m c hc hdisj hcg hsm n C hinj hC => ?_⟩
  have hcomp : CompactSpace Sph := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : SimplyConnectedSpace Sph := simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨h, hh, hside, hzero⟩ := exists_system hc hdisj hsm
  have hzeros : {y | h y = 0} ⊆ ⋃ i, range (c i) :=
    hzero.trans_subset (iUnion_subset fun k => range_subset_iff.2 fun a =>
      mem_iUnion.2 ⟨k.1, mem_range_self _⟩)
  set Y : Set N := cutComplement c ∩ {x | 0 ≤ g x}
  -- the collars in the side
  let c' : Fin m → Sph × ℝ → {x // 0 ≤ g x} := fun i p =>
    ⟨c i p, le_of_lt (show 0 < g (c i p) from hcg i (mem_range_self p))⟩
  have hc' : ∀ i, IsOpenEmbedding (c' i) := fun i => by
    refine ⟨IsEmbedding.of_comp ((hc i).continuous.subtype_mk _) continuous_subtype_val
      (hc i).isEmbedding, ?_⟩
    have : range (c' i) = Subtype.val ⁻¹' range (c i) := by
      ext z
      simp only [mem_range, mem_preimage, c', Subtype.ext_iff]
    rw [this]
    exact (hc i).isOpen_range.preimage continuous_subtype_val
  have hdisj' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)) := fun i j hij => by
    show Disjoint (range (c' i)) (range (c' j))
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 (hdisj hij) ⟨p, rfl⟩ ⟨q, congrArg Subtype.val hq⟩
  have hYval : Y = Subtype.val '' cutComplement c' := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy'⟩, fun i ⟨p, hp, e⟩ => hy i ⟨p, hp, congrArg Subtype.val e⟩, rfl⟩
    · rintro ⟨⟨z, hz'⟩, hz, rfl⟩
      exact ⟨fun i ⟨p, hp, e⟩ => hz i ⟨p, hp, Subtype.ext e⟩, hz'⟩
  -- the parts are the images of the pieces in the side
  have hlift : ∀ k, ∃ P ∈ cutPieces c', C k = Subtype.val '' P := fun k => by
    obtain ⟨-, x, hx, hCk⟩ := hC k
    rw [hYval] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨connectedComponentIn (cutComplement c') z, ⟨z, hz, rfl⟩, ?_⟩
    rw [hCk]
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨w, -, rfl⟩ := hYval.subset (connectedComponentIn_subset _ _ hy)
      refine ⟨w, ?_, rfl⟩
      set A := connectedComponentIn Y (z : N)
      have hA : Subtype.val '' ((Subtype.val : {x // 0 ≤ g x} → N) ⁻¹' A) = A :=
        image_preimage_eq_of_subset fun v hv =>
          ⟨⟨v, (connectedComponentIn_subset _ _ hv).2⟩, rfl⟩
      have hpre : IsPreconnected ((Subtype.val : {x // 0 ≤ g x} → N) ⁻¹' A) :=
        IsInducing.subtypeVal.isPreconnected_image.1
          (hA.symm ▸ isPreconnected_connectedComponentIn)
      refine hpre.subset_connectedComponentIn
        (mem_connectedComponentIn (hYval ▸ mem_image_of_mem _ hz)) (fun v hv => ?_) hy
      obtain ⟨v', hv', e⟩ := hYval.subset (connectedComponentIn_subset _ _ hv)
      exact Subtype.ext e ▸ hv'
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_
      rw [hYval]
      exact image_mono (connectedComponentIn_subset _ _)
  choose P hP hCP using hlift
  have hPinj : Injective P := fun a b e => hinj (by rw [hCP, hCP, e])
  have hPY : ∀ k, C k ⊆ Y := fun k => by
    obtain ⟨-, x, -, hCk⟩ := hC k
    rw [hCk]
    exact connectedComponentIn_subset _ _
  -- those which reach the edge
  let touch := Finset.univ.filter fun k => ∃ x ∈ C k, g x = 0
  let twisted := Finset.univ.filter fun k => ¬IsTwoTrivial (P k)
  let good := Finset.univ.filter fun k => (∀ x ∈ C k, g x ≠ 0) ∧ IsTwoTrivial (P k)
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ good ∪ twisted ∪ touch := fun k _ => by
    simp only [good, twisted, touch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h1 : ∃ x ∈ C k, g x = 0
    · exact .inr h1
    · by_cases h2 : IsTwoTrivial (P k)
      · exact .inl (.inl ⟨fun x hx hx0 => h1 ⟨x, hx, hx0⟩, h2⟩)
      · exact .inl (.inr h2)
  have htouch : touch.card ≤ D.card := by
    have hex : ∀ k ∈ touch, ∃ V ∈ D, (V ∩ C k).Nonempty := fun k hk => by
      obtain ⟨x, hx, hx0⟩ := (Finset.mem_filter.1 hk).2
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.1 (hDcov hx0)
      exact ⟨V, hV, x, hxV, hx⟩
    choose! V hV hVC using hex
    refine Finset.card_le_card_of_injOn V hV fun a ha b hb hab => hinj ?_
    obtain ⟨-, xa, -, hea⟩ := hC a
    obtain ⟨-, xb, -, heb⟩ := hC b
    have hsub : V a ⊆ Y := fun x hx => by
      have hx0 : g x = 0 := (hD _ (hV a ha)).2 hx
      refine ⟨fun i ⟨p, _, e⟩ => ?_, hx0.ge⟩
      have : 0 < g x := hcg i ⟨p, e⟩
      linarith
    obtain ⟨ya, hyaV, hyaC⟩ := hVC a ha
    obtain ⟨yb, hybV, hybC⟩ := hVC b hb
    have hin : V a ⊆ connectedComponentIn Y xa := by
      rw [connectedComponentIn_eq (hea.subset hyaC)]
      exact (hD _ (hV a ha)).1.subset_connectedComponentIn hyaV hsub
    rw [hea, heb, connectedComponentIn_eq (hin (hab ▸ hybV)),
      connectedComponentIn_eq (heb.subset hybC)]
  have htwisted : twisted.card ≤ Nat.card κ := by
    refine le_trans ?_ (ncard_not_isTwoTrivial_le hc' hdisj' T hT)
    rw [← Finset.card_image_of_injective _ hPinj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun Q hQ => ?_)
      ((finite_cutPieces hc' hdisj').subset fun Q hQ => hQ.1)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨hP k, (Finset.mem_filter.1 hk).2⟩
  have hgood : good.card ≤ Bc := by
    have hfinY := finite_cutPieces hc' hdisj'
    have hmem : ∀ k ∈ good, C k ∈ goodPieces K φ h := by
      intro k hk
      obtain ⟨hk0, hktt⟩ := (Finset.mem_filter.1 hk).2
      obtain ⟨hor, x, hx, hCk⟩ := hC k
      have hnp : ¬IsPlanar (C k) := hor.resolve_right fun ⟨y, hy, hy0⟩ => hk0 y hy hy0
      have hpos : C k ⊆ {y | 0 < g y} := fun y hy =>
        lt_of_le_of_ne (hPY k hy).2 (Ne.symm (hk0 y hy))
      have hxC : x ∈ C k := hCk.superset (mem_connectedComponentIn hx)
      -- the part is open in the side of the system
      set R : Set N := ⋃ Q ∈ cutPieces c' \ {P k}, Subtype.val '' Q
      have hR : IsClosed R := (hfinY.sdiff).isClosed_biUnion fun Q hQ => by
        have hQc : IsClosed Q := by
          obtain ⟨z, -, rfl⟩ := hQ.1
          exact isClosed_component (isClosed_cutComplement hc') z
        exact (hQc.isCompact.image continuous_subtype_val).isClosed
      set O : Set N := {y | 0 < g y} \ R
      have hOC : O ∩ cutComplement c ⊆ C k := by
        rintro y ⟨⟨hyg, hyR⟩, hy⟩
        obtain ⟨w, hw, rfl⟩ := hYval.subset ⟨hy, le_of_lt (show 0 < g y from hyg)⟩
        by_contra hn
        refine hyR (mem_iUnion₂.2 ⟨connectedComponentIn (cutComplement c') w,
          ⟨⟨w, hw, rfl⟩, fun e => hn ?_⟩, w, mem_connectedComponentIn hw, rfl⟩)
        rw [hCP k]
        exact ⟨w, (mem_singleton_iff.1 e) ▸ mem_connectedComponentIn hw, rfl⟩
      have hCO : C k ⊆ O := fun y hy => ⟨hpos hy, fun hyR => by
        obtain ⟨Q, ⟨hQ, hne⟩, w, hw, rfl⟩ := mem_iUnion₂.1 hyR
        obtain ⟨w', hw', e⟩ := (hCP k).subset hy
        rw [Subtype.ext e] at hw'
        obtain ⟨z, hz, hQz⟩ := hQ
        obtain ⟨z', hz', hPz⟩ := hP k
        exact hne (mem_singleton_iff.2 (by
          rw [hQz, hPz, connectedComponentIn_eq (hQz.subset hw),
            connectedComponentIn_eq (hPz.subset hw')]))⟩
      have hCcl : IsClosed (C k) := by
        rw [hCP k]
        obtain ⟨z, -, hPz⟩ := hP k
        rw [hPz]
        exact ((isClosed_component (isClosed_cutComplement hc') z).isCompact.image
          continuous_subtype_val).isClosed
      refine ⟨⟨x, ?_, ?_⟩, fun y hy => hgK (hPY k hy).2, ?_, hnp⟩
      · exact hside.superset (hx.1)
      · rw [piece, hside]
        refine Subset.antisymm ?_ ?_
        · rw [hCk]
          exact connectedComponentIn_mono x inter_subset_left
        · have hpre := isPreconnected_connectedComponentIn (F := cutComplement c) (x := x)
          by_contra hns
          obtain ⟨y, hy, hyC⟩ := not_subset.1 hns
          obtain ⟨w, hw, hwO, hwC⟩ := hpre O (C k)ᶜ ((isOpen_lt continuous_const
            hg.contMDiff.continuous).sdiff hR) hCcl.isOpen_compl
            (fun z _ => (em (z ∈ C k)).imp (fun h' => hCO h') id)
            ⟨x, mem_connectedComponentIn hx.1, hCO hxC⟩ ⟨y, hy, hyC⟩
          exact hwC (hOC ⟨hwO, connectedComponentIn_subset _ _ hw⟩)
      · refine isTwoTrivial_of_homeomorph ?_ hktt
        exact (Homeomorph.setCongr (hCP k)).trans
          (IsEmbedding.subtypeVal.homeomorphImage (P k)).symm
    have hsub : ((good.image C : Finset (Set N)) : Set (Set N)) ⊆ goodPieces K φ h := by
      intro Q hQ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
      exact hmem k hk
    have := (Set.encard_le_encard hsub).trans (hcore h hh fun y hy => ?_)
    · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj] at this
      exact_mod_cast this
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hzeros hy)
      exact hgK (le_of_lt (show 0 < g y from hcg i hi))
  have := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end KneserMilnor
