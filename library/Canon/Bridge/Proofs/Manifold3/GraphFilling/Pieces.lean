/-
A piece beside maximal small sides of collared tori.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pieces with small outer sides

In an irreducible 3-manifold without collared tori injective on fundamental groups each of
finitely many disjoint collared tori bounds a solid torus or a set in a cell on one side, its
small side.
Beside a maximal small side, away from it, lies a piece of the cut all of whose tori have their
small sides outside it.

## Main results

* `Manifold3.GraphFilling.exists_piece_of_small_sides`
-/

noncomputable section

open Set Function Topology Metric
open Canon (SolidTorus IsTube)
open scoped Manifold Real

namespace Manifold3.GraphFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- A homeomorphism supported near a collared torus moves it to the height `s` of absolute value
at most one. -/
theorem exists_push_level {e : Canon.Torus × ℝ → X} (he : IsOpenEmbedding e) {s : ℝ}
    (hs : |s| ≤ 1) :
    ∃ (Ψ : X ≃ₜ X) (r : ℝ ≃o ℝ), r 0 = s ∧ ∀ x t, Ψ (e (x, t)) = e (x, r t) := by
  let f : ℝ → ℝ := fun t => t + s * max 0 (1 - |t| / 3)
  have hb : ∀ t, |s * max 0 (1 - |t| / 3)| ≤ 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    exact mul_le_one₀ hs (le_max_left _ _)
      (max_le zero_le_one (by linarith [abs_nonneg t]))
  have hmono : StrictMono f := fun a b hab => by
    have h1 : |max 0 (1 - |b| / 3) - max 0 (1 - |a| / 3)| ≤ (b - a) / 3 := by
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - |b| / 3 - (1 - |a| / 3) = (|a| - |b|) / 3 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub a b).trans_eq
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)])) (by norm_num)
    have h2 : |s * (max 0 (1 - |b| / 3) - max 0 (1 - |a| / 3))| ≤ (b - a) / 3 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h1
    simp only [f]
    nlinarith [abs_le.1 h2]
  have hfc : Continuous f := by fun_prop
  have hsurj : Surjective f := fun y => by
    have h := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith) hfc.continuousOn
      (a := y - 1) (b := y + 1)
    exact ((h ⟨by simp only [f]; linarith [abs_le.1 (hb (y - 1))],
      by simp only [f]; linarith [abs_le.1 (hb (y + 1))]⟩).imp fun t ht => ht.2)
  let r := StrictMono.orderIsoOfSurjective f hmono hsurj
  have hr : ∀ t, r t = f t := fun t => rfl
  obtain ⟨Ψ, hΨ, -⟩ := Canon.exists_homeomorph_extend he
    ((Homeomorph.refl Canon.Torus).prodCongr r.toHomeomorph)
    (K := univ ×ˢ Icc (-3) 3) (isCompact_univ.prod isCompact_Icc) fun p hp => by
      have h3 : 3 ≤ |p.2| := by
        by_contra h
        exact hp ⟨mem_univ _, abs_le.1 (le_of_lt (not_le.1 h))⟩
      refine Prod.ext rfl ?_
      show r p.2 = p.2
      simp only [hr, f, max_eq_left (show 1 - |p.2| / 3 ≤ 0 by linarith), mul_zero, add_zero]
  exact ⟨Ψ, r, by simp [hr, f], fun x t => hΨ (x, t)⟩

variable [SecondCountableTopology X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- **A piece with small outer sides.** In an irreducible manifold without collared tori injective
on fundamental groups, one piece of the cut along disjoint collared tori has a collared torus for
each end, and each of them bounds outside the piece a solid torus or a set in a cell. -/
theorem exists_piece_of_small_sides (hirr : IsIrreducible X) (x₀ : X)
    (hnt : ∀ (c : Canon.Torus × ℝ → X) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)))
    {ι : Type*} [Finite ι] {e : ι → Canon.Torus × ℝ → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hdis : Pairwise (Disjoint on fun i => range (e i))) :
    ∃ y ∈ (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, ∃ C : Set X,
      C = connectedComponentIn (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y ∧ IsClosed C ∧
      ∃ (J : Set ι) (e' : J → Canon.Torus × ℝ → X), (∀ k, IsOpenEmbedding (e' k)) ∧
        (∀ k p, e' k p ∈ C ↔ p.2 ≤ 0) ∧ Pairwise (Disjoint on fun k => range (e' k)) ∧
        (frontier C ⊆ ⋃ k, range fun x => e' k (x, 0)) ∧
        ∀ k, ∃ W : Set X, IsClosed W ∧ (frontier W ⊆ range fun x => e' k (x, 0)) ∧
          (∀ p, e' k p ∈ W ↔ 0 ≤ p.2) ∧
          ((∃ σ : SolidTorus → X, IsTube σ ∧ range σ = W ∧
              σ '' range SolidTorus.boundaryMap = range fun x => e' k (x, 0)) ∨
            ∃ φ : EuclideanSpace ℝ (Fin 3) → X, IsOpenEmbedding φ ∧ W ⊆ range φ) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set cut : Set X := (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hcut
  have hcutc : IsClosed cut := (isOpen_iUnion fun i =>
    (he i).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hcutmem : ∀ k p, e k p ∈ cut ↔ 1 ≤ |p.2| := by
    intro k p
    rw [hcut, mem_compl_iff, mem_iUnion]
    constructor
    · intro h
      by_contra hlt
      exact h ⟨k, p, abs_lt.1 (not_le.1 hlt), rfl⟩
    · rintro h ⟨l, w, hw, hwp⟩
      obtain rfl : l = k := by
        by_contra hlk
        exact disjoint_left.1 (hdis hlk) ⟨w, hwp⟩ (mem_range_self p)
      rw [(he l).injective hwp] at hw
      exact absurd h (not_le.2 (abs_lt.2 hw))
  -- the small sides
  have hsmall : ∀ k, ∃ (W : Set X) (ε : ℝ), |ε| = 1 ∧ IsClosed W ∧
      (frontier W ⊆ range fun x => e k (x, 0)) ∧ (∀ p, e k p ∈ W ↔ 0 ≤ ε * p.2) ∧
      ((∃ σ : SolidTorus → X, IsTube σ ∧ range σ = W ∧
          σ '' range SolidTorus.boundaryMap = range fun x => e k (x, 0)) ∨
        ∃ φ : EuclideanSpace ℝ (Fin 3) → X, IsOpenEmbedding φ ∧ W ⊆ range φ) := by
    intro k
    have hsides : ∀ W : Set X, IsClosed W → (frontier W ⊆ range fun x => e k (x, 0)) →
        (interior W).Nonempty → W ≠ univ → ∃ ε : ℝ, |ε| = 1 ∧ ∀ p, e k p ∈ W ↔ 0 ≤ ε * p.2 := by
      intro W hW hfr hne hu
      rcases CompressibleTorus.side_or_side (he k) hW hfr hne hu with hs | hs
      · exact ⟨-1, by norm_num, fun p => (hs p).trans (by simp)⟩
      · exact ⟨1, by norm_num, fun p => (hs p).trans (by simp)⟩
    rcases CompressibleTorus.exists_tube_or_region hirr (he k) (1, 1)
        (hnt _ (he k)) with ⟨σ, hσ, hσb⟩ |
      ⟨φ, R, U, j, σ, hφ, hU, hUne, hUφ, hUfr, -, -, -, -, -, -, -⟩
    · obtain ⟨-, hcl, hσfr, hσne, hσu⟩ := CompressibleTorus.tube_region hσ
      obtain ⟨ε, hε, hs⟩ := hsides _ hcl (hσfr.trans hσb.subset) hσne hσu
      exact ⟨range σ, ε, hε, hcl, hσfr.trans hσb.subset, hs, Or.inl ⟨σ, hσ, rfl, hσb⟩⟩
    · have hVu : closure U ≠ univ := fun h => by
        have hcl : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R = univ := by
          refine eq_univ_of_forall fun x => ?_
          obtain ⟨y, hy, hyx⟩ := hUφ (h ▸ mem_univ (φ x))
          rwa [← hφ.injective hyx]
        exact noncompact_univ _ (hcl ▸ isCompact_closedBall 0 R)
      obtain ⟨ε, hε, hs⟩ := hsides _ isClosed_closure (frontier_closure_subset.trans hUfr)
        (hUne.mono (interior_maximal subset_closure hU)) hVu
      exact ⟨closure U, ε, hε, isClosed_closure, frontier_closure_subset.trans hUfr, hs,
        Or.inr ⟨φ, hφ, hUφ.trans (image_subset_range _ _)⟩⟩
  choose W ε hε hW hWfr hWs hWkind using hsmall
  -- a connected set off the level of a torus lies in its small side or misses it
  have hdich : ∀ k (A : Set X), IsPreconnected A → (∀ x, e k (x, 0) ∉ A) →
      A ⊆ interior (W k) ∨ A ⊆ (W k)ᶜ := by
    intro k A hA hlev
    refine IsPreconnected.subset_or_subset isOpen_interior (hW k).isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun z hz => ?_) hA
    by_cases hzW : z ∈ W k
    · refine Or.inl (by_contra fun hzi => ?_)
      obtain ⟨x, rfl⟩ := hWfr k ⟨subset_closure hzW, hzi⟩
      exact hlev x hz
    · exact Or.inr hzW
  suffices key : ∀ y ∈ cut, (∀ k p, e k p ∈ connectedComponentIn cut y → e k p ∉ W k) → _ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact key x₀ (by simp [hcut]) fun k => hι.elim k
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.finite_range W).exists_maximal (range_nonempty W)
    have hεi : ε i * ε i = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    set y := e i (((1 : Circle), (1 : Circle)), -ε i) with hy
    have hyW : y ∉ W i := fun h => by
      have := (hWs i _).1 h
      linarith [hεi, mul_neg (ε i) (ε i)]
    have hyc : y ∈ cut := (hcutmem i _).2 (by simp [hε])
    refine key y hyc fun k p hp => ?_
    have hCcut : ∀ l x, e l (x, 0) ∉ connectedComponentIn cut y := fun l x h => by
      have := (hcutmem l (x, 0)).1 (connectedComponentIn_subset _ _ h)
      norm_num at this
    rcases hdich k _ isPreconnected_connectedComponentIn (hCcut k) with hin | hout
    · exfalso
      have hyk : y ∈ W k := interior_subset (hin (mem_connectedComponentIn hyc))
      have hki : k ≠ i := fun h => hyW (h ▸ hyk)
      have hri : range (e i) ⊆ interior (W k) :=
        (hdich k _ (isPreconnected_range (he i).continuous) fun x h =>
          disjoint_left.1 (hdis hki) (mem_range_self _) h).resolve_right fun h =>
            h (mem_range_self _) hyk
      have hCi : connectedComponentIn cut y ⊆ (W i)ᶜ :=
        (hdich i _ isPreconnected_connectedComponentIn (hCcut i)).resolve_left fun h =>
          hyW (interior_subset (h (mem_connectedComponentIn hyc)))
      have hrk : range (e k) ⊆ (W i)ᶜ :=
        (hdich i _ (isPreconnected_range (he k).continuous) fun x h =>
          disjoint_left.1 (hdis hki) h (mem_range_self _)).resolve_left fun h =>
            hCi hp (interior_subset (h (mem_range_self p)))
      have hopen : W i ∩ (W k)ᶜ = interior (W i) ∩ (W k)ᶜ := by
        refine subset_antisymm (fun z ⟨hz, hzk⟩ => ⟨by_contra fun hzi => ?_, hzk⟩)
          (inter_subset_inter_left _ interior_subset)
        obtain ⟨x, rfl⟩ := hWfr i ⟨subset_closure hz, hzi⟩
        exact hzk (interior_subset (hri (mem_range_self _)))
      have hclosed : W i ∩ (W k)ᶜ = W i ∩ (interior (W k))ᶜ := by
        refine subset_antisymm (inter_subset_inter_right _ (compl_subset_compl.2 interior_subset))
          fun z ⟨hz, hzk⟩ => ⟨hz, fun hzk' => ?_⟩
        obtain ⟨x, rfl⟩ := hWfr k ⟨subset_closure hzk', hzk⟩
        exact hrk (mem_range_self _) hz
      have hclop : IsClopen (W i ∩ (W k)ᶜ) :=
        ⟨hclosed ▸ (hW i).inter isOpen_interior.isClosed_compl,
          hopen ▸ isOpen_interior.inter (hW k).isOpen_compl⟩
      rcases isClopen_iff.1 hclop with h | h
      · refine hyW (hi (mem_range_self k) (fun z hz => by_contra fun hzk => ?_) hyk)
        exact h.subset ⟨hz, hzk⟩
      · exact hyW (h.ge (mem_univ y)).1
    · exact hout hp
  intro y hy hsink
  refine ⟨y, hy, ?_⟩
  set C := connectedComponentIn cut y with hC
  have hCcl : IsClosed C := by
    rw [hC, connectedComponentIn_eq_image hy]
    exact hcutc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hCsub : C ⊆ cut := connectedComponentIn_subset _ _
  -- the collars at the ends of the domain
  let J : Set ι := {k | ∃ p, e k p ∈ C}
  have hεε : ∀ k, ε k * ε k = 1 := fun k => by rw [← abs_mul_abs_self, hε, one_mul]
  have hneg : ∀ k p, e k p ∈ C → ε k * p.2 ≤ -1 := fun k p h => by
    have h1 := (hcutmem k p).1 (hCsub h)
    have h2 : ¬ 0 ≤ ε k * p.2 := fun h' => hsink k p h ((hWs k p).2 h')
    have h3 : |ε k * p.2| = |p.2| := by rw [abs_mul, hε, one_mul]
    rw [← h3, abs_of_neg (not_le.1 h2)] at h1
    linarith
  let g : ℝ → ℝ := fun t => 2 / π * Real.arctan t
  have hg : ∀ t, |g t| < 1 := fun t => by
    have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    simp only [g, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
    calc 2 / π * |Real.arctan t| < 2 / π * (π / 2) := mul_lt_mul_of_pos_left h (by positivity)
      _ = 1 := by field_simp
  have hgm : StrictMono g := Real.arctan_strictMono.const_mul (by positivity)
  have hg0 : g 0 = 0 := by simp [g]
  let e' : J → Canon.Torus × ℝ → X := fun k p => e k (p.1, -ε k * (1 - g p.2))
  have he' : ∀ k, IsOpenEmbedding (e' k) := fun k => by
    refine CompressibleTorus.isOpenEmbedding_collar
      ((he k).continuous.comp (by fun_prop)) fun a b h => ?_
    have h' := Prod.ext_iff.1 ((he k).injective h)
    refine Prod.ext h'.1 (hgm.injective ?_)
    have hε0 : -ε k ≠ 0 := fun h0 => by simpa [neg_eq_zero.1 h0] using hεε k
    linarith [mul_left_cancel₀ hε0 h'.2]
  have hheight : ∀ (k : J) t, |(-ε k * (1 - g t))| = 1 - g t := fun k t => by
    rw [abs_mul, abs_neg, hε, one_mul, abs_of_pos]
    linarith [(abs_lt.1 (hg t)).2]
  have hside : ∀ k p, e' k p ∈ C ↔ p.2 ≤ 0 := by
    rintro ⟨k, q, hq⟩ ⟨x, t⟩
    constructor
    · intro h
      have h1 := (hcutmem k _).1 (hCsub h)
      rw [hheight ⟨k, q, hq⟩] at h1
      exact hgm.le_iff_le.1 (by linarith [hg0])
    · intro ht
      let H : Set X := e k '' (univ ×ˢ {r : ℝ | ε k * r ≤ -1})
      have hHc : IsPreconnected H := (isPreconnected_univ.prod
        (convex_halfSpace_le (IsLinearMap.isLinearMap_smul (ε k)) (-1)).isPreconnected).image _
          (he k).continuous.continuousOn
      have hHcut : H ⊆ cut := by
        rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
        refine (hcutmem k w).2 ?_
        have : |ε k * w.2| = |w.2| := by rw [abs_mul, hε, one_mul]
        rw [← this]
        exact le_trans (by linarith [show ε k * w.2 ≤ -1 from hw]) (neg_le_abs _)
      have hqH : e k q ∈ H := ⟨q, ⟨mem_univ _, hneg k q hq⟩, rfl⟩
      have hHC : H ⊆ C := by
        rw [hC, connectedComponentIn_eq hq]
        exact hHc.subset_connectedComponentIn hqH hHcut
      refine hHC ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
      have := hgm.monotone (show t ≤ 0 from ht)
      show ε k * (-ε k * (1 - g t)) ≤ -1
      nlinarith [hεε k, hg0]
  have hdis' : Pairwise (Disjoint on fun k => range (e' k)) := fun k l hkl => by
    have h : Disjoint (range (e k.1)) (range (e l.1)) := hdis fun h => hkl (Subtype.ext h)
    have hr : ∀ k : J, range (e' k) ⊆ range (e k.1) := fun k => by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    exact h.mono (hr k) (hr l)
  have hlev0 : ∀ (k : J) x, e' k (x, 0) = e k (x, -ε k) := fun k x => by
    simp [e', hg0]
  have hfr : frontier C ⊆ ⋃ k, range fun x => e' k (x, 0) := by
    intro z hz
    have hzC : z ∈ C := hCcl.frontier_subset hz
    have hcl : IsClosed (⋃ k, e k '' (univ ×ˢ Icc (-1 : ℝ) 1)) := isClosed_iUnion_of_finite
      fun k => ((isCompact_univ.prod isCompact_Icc).image (he k).continuous).isClosed
    by_cases hzb : z ∈ ⋃ k, e k '' (univ ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨k, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hzb
      refine mem_iUnion.2 ⟨⟨k, p, hzC⟩, p.1, ?_⟩
      have h1 := hneg k p hzC
      have h2 : |p.2| ≤ 1 := abs_le.2 hp
      have h3 : |ε k * p.2| = |p.2| := by rw [abs_mul, hε, one_mul]
      have h4 : ε k * p.2 = -1 := le_antisymm h1 (by linarith [neg_abs_le (ε k * p.2)])
      have h5 : p.2 = -ε k := by
        calc p.2 = ε k * (ε k * p.2) := by rw [← mul_assoc, hεε, one_mul]
          _ = -ε k := by rw [h4, mul_neg, mul_one]
      exact (hlev0 ⟨k, p, hzC⟩ p.1).trans (by rw [← h5])
    · refine absurd ?_ hz.2
      have hO : (⋃ k, e k '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ⊆ cut := compl_subset_compl.2
        (iUnion_mono fun k => image_mono fun p hp => ⟨mem_univ _, le_of_lt hp.1, le_of_lt hp.2⟩)
      refine interior_maximal ?_ hcl.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hzb)
      rw [hC, connectedComponentIn_eq hzC]
      exact connectedComponentIn_mono z hO
  refine ⟨C, rfl, hCcl, J, e', he', hside, hdis', hfr, fun k => ?_⟩
  obtain ⟨Ψ, r, hr0, hΨ⟩ := exists_push_level (he k) (s := -ε k) (by simp [hε])
  have hlev : (Ψ '' range fun x => e k (x, 0)) = range fun x => e' k (x, 0) := by
    rw [← range_comp]
    exact congrArg range (funext fun x => by simp [hΨ, hr0, hlev0])
  refine ⟨Ψ '' W k, Ψ.isClosedMap _ (hW k), ?_, fun p => ?_, ?_⟩
  · rw [← Ψ.image_frontier, ← hlev]
    exact image_mono (hWfr k)
  · have hp : e' k p = Ψ (e k (p.1, r.symm (-ε k * (1 - g p.2)))) := by
      rw [hΨ, r.apply_symm_apply]
    rw [hp, Ψ.injective.mem_set_image, hWs]
    rcases eq_or_eq_neg_of_abs_eq (hε k) with h | h
    · simp only [h, one_mul, r.le_symm_apply, hr0]
      rw [← hgm.le_iff_le (a := (0 : ℝ)), hg0]
      constructor <;> intro h' <;> linarith
    · simp only [h, neg_one_mul, neg_neg, one_mul, neg_nonneg, r.symm_apply_le, hr0]
      rw [← hgm.le_iff_le (a := (0 : ℝ)), hg0]
      constructor <;> intro h' <;> linarith
  · rcases hWkind k with ⟨σ, hσ, hσW, hσb⟩ | ⟨φ, hφ, hWφ⟩
    · obtain ⟨f, hf, hσf⟩ := hσ
      refine Or.inl ⟨Ψ ∘ σ, ⟨Ψ ∘ f, Ψ.isOpenEmbedding.comp hf, fun q => congrArg Ψ (hσf q)⟩,
        by rw [range_comp, hσW], ?_⟩
      rw [image_comp, hσb, hlev]
    · exact Or.inr ⟨Ψ ∘ φ, Ψ.isOpenEmbedding.comp hφ, by
        rw [range_comp]; exact image_mono hWφ⟩

end Manifold3.GraphFilling
